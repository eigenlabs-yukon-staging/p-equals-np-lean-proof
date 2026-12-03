import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

# Evidence harness for the P/NP Lean proof ladder. It executes no Lean code itself (the
# verifier image is a network-less Python image without Lean). It checks, from the submitted
# bytes alone: (1) the target theorems and exact statements, (2) forbidden tokens, (3) that the
# helper import closure is fully included, (4) that every helper file is byte-identical to the
# pinned reference commit (git blob SHA-1), and (5) that the recorded reference-checker runs in
# evidence/checker-runs.log are ACCEPTED verdicts whose MANIFEST sha256 values equal the sha256
# of the submitted files. If node, lake and tools/check-lean.mjs exist it also reruns the real
# checker.

REF_COMMIT = "a9ad395e8fab5537a9017734c14360773f375cd8"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "P_subset_NP": (50, "PEqualNP.Library.P ⊆ PEqualNP.Library.NP"),
    "NPHard_mem_P_collapse": (65, "∀ L : Language Bool, PEqualNP.Library.NPHard L → L ∈ PEqualNP.Library.P → PEqualNP.Library.NP ⊆ PEqualNP.Library.P"),
    "NPComplete_mem_P_iff": (65, "∀ L : Language Bool, PEqualNP.Library.NPComplete L → (L ∈ PEqualNP.Library.P ↔ PEqualNP.Library.P = PEqualNP.Library.NP)"),
    "NP_reduction_closed": (65, "∀ L₁ L₂ : Language Bool, PEqualNP.Library.PolyTimeReducible L₁ L₂ → L₂ ∈ PEqualNP.Library.NP → L₁ ∈ PEqualNP.Library.NP"),
}
# git blob SHA-1 of each file at the pinned reference commit (git ls-tree -r a9ad395 ...).
REF_BLOBS = {
    "lean/PEqualNP/Defs/Base.lean": "0ccca47235ea568599d880b39b094e50adb7e21d",
    "lean/PEqualNP/Library/L007.lean": "38d020e3ad39c4837d0e210537c8c7ac05156a9a",
    "lean/PEqualNP/Library/L010.lean": "05cc995beb7c21c3b72d0eeb1b594bd3be6c962b",
    "lean/PEqualNP/Library/L017.lean": "18866383d5a32f5555beb05f3ecb7660c261b600",
    "lean/PEqualNP/Library/L045.lean": "fe978172a7b1c178a74669e284b2acc37fc3dca6",
    "lean/PEqualNP/Library/L055.lean": "53ce9e76b5bcbf01874d540ab184a7f2baf37419",
    "lean/PEqualNP/Library/Machines/AllTrue.lean": "c65e24c9baadc58c30825d4f7f1df49d0904e133",
    "lean/PEqualNP/Library/Machines/Clock.lean": "29b7f77f3e9115f917e65b4d4d0e47d914c363c2",
    "lean/PEqualNP/Library/Machines/Compose.lean": "c91178b9d585297cff40a727b392c85805305de2",
    "lean/PEqualNP/Library/Machines/ComposeRun.lean": "16d36d14421a59f1b100e6eb0c61f205fb22ffd6",
    "lean/PEqualNP/Library/Machines/ConstList.lean": "ae4a9b7b959e5baa303fa8f853c1c8f1ee5ca9a7",
    "lean/PEqualNP/Library/Machines/FilterMap.lean": "ae43a3e04b2eaf990e16df51d16e75de94822cfb",
    "lean/PEqualNP/Library/Machines/First.lean": "9700f05aec5ff27c94308a0efd1210dbbe91b155",
    "lean/PEqualNP/Library/Machines/FirstG.lean": "a9be3441e621403d84953ef58a825fc76efe4610",
    "lean/PEqualNP/Library/Machines/FirstGRun.lean": "1e1a9a77f9016563b60295250d88780bb3cc2dc7",
    "lean/PEqualNP/Library/Machines/FirstPoly.lean": "9f9856354a650d40691e9536bcd874b02181bc10",
    "lean/PEqualNP/Library/Machines/FirstRun.lean": "c4daffc7ff2e20088132534419932b915ce26c9d",
    "lean/PEqualNP/Library/Machines/LenLE.lean": "37495926365398dc761ecf4b736abf2c0358a04a",
    "lean/PEqualNP/Library/Machines/Mul.lean": "494d809038aa124451b3d0fa02f3b2c56cbfc454",
    "lean/PEqualNP/Library/Machines/NormalForm.lean": "fc70f98b587bb2ad66e25392239901c424b6538d",
    "lean/PEqualNP/Library/Machines/Pairing.lean": "76842d19caf496f31af2e20d68f1de97efb1e101",
    "lean/PEqualNP/Library/Machines/ReduceNP.lean": "88f99701621bb1ce4e57eefd3d8a9a483e52db2c",
    "lean/PEqualNP/Library/Machines/Run.lean": "960e23b436cca022b12deb24caf0d3b7e37b11d8",
    "lean/PEqualNP/Library/Machines/TwoPass.lean": "140c4a76b1f7b2bea2f69c6d0ae723b8f7a91165",
}
BAD = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe|@\[extern|@\[implemented_by)", re.M)
REDEF = re.compile(r"^\s*(def|abbrev|structure|inductive|class|instance)\s+(PEqualNP\.Library\.)?(P|NP|NPHard|NPComplete|PolyTimeReducible|DecidableInPolyTime|ComputableInPolyTime|encodePair)\b", re.M)


def norm(s):
    return " ".join(s.split())


def main():
    inp = json.load(sys.stdin)
    timeout = int(inp.get("timeout_seconds", 300))
    root = Path("/snapshot/files") if Path("/snapshot/files").is_dir() else Path.cwd()
    files = {p.relative_to(root).as_posix(): p.read_bytes() for p in sorted(root.rglob("*.lean"))}
    res = {"reference_commit_requested": inp.get("reference_commit"), "reference_commit_pinned": REF_COMMIT,
           "lean_files": len(files), "problems": []}
    prob = res["problems"]
    if inp.get("reference_commit") != REF_COMMIT:
        prob.append("input reference_commit differs from the pinned commit")

    # 1. targets and exact statements
    tgt = []
    for name, (pts, stmt) in TARGETS.items():
        rel = f"lean/PEqualNP/Outside/{name}.lean"
        text = files.get(rel, b"").decode("utf-8", "replace")
        m = re.search(r"theorem\s+PEqualNP\.Outside\." + name + r"\s*:(.*?)(:=)", text, re.S)
        ok = bool(m) and norm(m.group(1)) == norm(stmt)
        tgt.append({"theorem": "PEqualNP.Outside." + name, "file": rel, "rung": pts, "statement": stmt,
                    "present": rel in files, "statement_exact": ok})
        if not ok:
            prob.append(f"target {name} missing or statement differs")
    res["targets"] = tgt

    # 2. forbidden tokens and local redefinitions of reference notions
    res["forbidden_tokens"] = [{"file": f, "token": m.group(0).strip()} for f, b in files.items()
                               for m in BAD.finditer(b.decode("utf-8", "replace"))][:20]
    res["local_redefinitions"] = [{"file": f, "decl": m.group(0).strip()} for f, b in files.items()
                                  for m in REDEF.finditer(b.decode("utf-8", "replace"))
                                  if f != "lean/PEqualNP/Defs/Base.lean"][:20]
    if res["forbidden_tokens"]:
        prob.append("forbidden token present")
    if res["local_redefinitions"]:
        prob.append("local redefinition of a reference notion")

    # 3. helper import closure is included (Defs root and Mathlib are the pinned environment)
    missing = set()
    for f, b in files.items():
        for line in b.decode("utf-8", "replace").splitlines():
            if line.startswith("import "):
                mod = line.split()[1]
                if mod.startswith("PEqualNP.") and not mod.startswith("PEqualNP.Defs"):
                    if "lean/" + mod.replace(".", "/") + ".lean" not in files:
                        missing.add(mod)
                elif not (mod == "Mathlib" or mod.startswith("Mathlib.") or mod.startswith("PEqualNP.Defs")):
                    missing.add(mod)
    res["unresolved_imports"] = sorted(missing)
    if missing:
        prob.append("helper import closure incomplete")

    # 4. byte identity of helper files with the pinned reference commit
    blob = lambda b: hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()
    diff = [r for r, h in REF_BLOBS.items() if r not in files or blob(files[r]) != h]
    extra = [r for r in files if r not in REF_BLOBS and not r.startswith("lean/PEqualNP/Outside/")]
    res["reference_identical_helpers"] = len(REF_BLOBS) - len(diff)
    res["reference_mismatches"], res["unlisted_non_outside_files"] = diff, extra
    if diff or extra:
        prob.append("helper files differ from the pinned reference")

    # 5. recorded checker verdicts versus submitted bytes
    sha = {("lean/" + r[len("lean/"):]): hashlib.sha256(b).hexdigest() for r, b in files.items()}
    log = (root / "evidence" / "checker-runs.log")
    runs = []
    text = log.read_text("utf-8", "replace") if log.exists() else ""
    for block in text.split("===== RUN ")[1:]:
        name = block.split("\n", 1)[0].strip()
        st = re.search(r"^STATEMENT_FILE: (.*)$", block, re.M)
        acc = re.search(r"^ACCEPTED \(check\): (\S+); axioms \[([^\]]*)\]", block, re.M)
        man = re.search(r"^MANIFEST (\{.*\})$", block, re.M)
        r = {"run": name, "accepted_line": bool(acc)}
        r["statement_matches_target"] = bool(st) and name in TARGETS and norm(st.group(1)) == norm(TARGETS[name][1])
        r["theorem_matches"] = bool(acc) and acc.group(1).rstrip(";") == "PEqualNP.Outside." + name
        axioms = {a.strip() for a in acc.group(2).split(",")} if acc else set()
        r["axioms"], r["axioms_allowed"] = sorted(axioms), bool(acc) and axioms <= ALLOWED_AXIOMS
        bad = []
        if man:
            m = json.loads(man.group(1))
            for e in m["rests_on"] + [d for d in m["defs"] if d["module"] == "PEqualNP.Defs.Base"]:
                rel = "lean/" + e["module"].replace(".", "/") + ".lean"
                if sha.get(rel) != e["sha256"]:
                    bad.append(e["module"])
            r["manifest_rests_on"] = [e["module"] for e in m["rests_on"]]
        r["manifest_hash_mismatches"] = bad if man else ["no MANIFEST"]
        r["consistent"] = all([r["accepted_line"], r["statement_matches_target"], r["theorem_matches"],
                               r["axioms_allowed"], not r["manifest_hash_mismatches"]])
        runs.append(r)
    res["recorded_reference_checker_runs"] = runs
    if sorted(r["run"] for r in runs if r["consistent"]) != sorted(TARGETS):
        prob.append("a target lacks a consistent recorded ACCEPTED run")

    # 6. live rerun of the real checker when the environment has it (not in the verifier image)
    live = []
    checker = root / "tools" / "check-lean.mjs"
    if checker.exists() and shutil.which("node") and shutil.which("lake"):
        import tempfile
        for name, (_, stmt) in TARGETS.items():
            with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
                f.write(stmt + "\n")
            try:
                p = subprocess.run(["node", str(checker), f"lean/PEqualNP/Outside/{name}.lean", f.name, "check"],
                                   cwd=root, text=True, capture_output=True, timeout=timeout)
                live.append({"target": name, "returncode": p.returncode, "tail": (p.stdout + p.stderr)[-400:]})
            except Exception as e:
                live.append({"target": name, "error": str(e)[:200]})
    res["live_checker"] = live or "unavailable in this environment (no Lean toolchain / Mathlib / network); see recorded runs"
    res["static_and_recorded_evidence_consistent"] = not prob
    res["highest_rung_claimed"] = 65
    print(json.dumps(res, indent=1, sort_keys=True, ensure_ascii=False))


main()

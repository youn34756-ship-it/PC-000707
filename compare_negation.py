"""Independent comparator test of the negation. Never edits the PC package or issues a score."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
project = Path(sys.argv[1]).resolve() / "tests/verifier/lean"
source = (project / "Challenge.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "a72c4bc3050d3efd86b56e3997c260c49211af2cd271f6ae567951418742f854"
name = "kaplanYorke_exceptional_nowhereDense"
defs, decl = source.decode().split("theorem " + name + " ")
binders, conclusion = decl.split(" :\n    ", 1)
target, _ = conclusion.split(" := by ", 1)
assert (root / "submission/Solution.lean").read_bytes().startswith(
    source.split(b"open PhysicsCommons.KaplanYorke in")[0])
dual = defs + "theorem not_" + name + " :\n    ¬ (∀ " + binders + ", " + target + ") := by sorry\n"
config = dict(challenge_module="Challenge", solution_module="Solution",
              theorem_names=["not_" + name],
              permitted_axioms=["propext", "Quot.sound", "Classical.choice"])
envdir = "/opt/lean-env"
with tempfile.TemporaryDirectory(prefix="dual707-") as tmp:
    work = Path(tmp)
    for item in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]:
        shutil.copyfile(project / item, work / item)
    shutil.copyfile(root / "submission/Solution.lean", work / "Solution.lean")
    (work / "Challenge.lean").write_text(dual, encoding="utf-8")
    (work / "dual.json").write_text(json.dumps(config), encoding="utf-8")
    env = {"PATH": envdir + "/elan/toolchains/leanprover--lean4---v4.35.0/bin:" +
           envdir + "/bin:/usr/bin:/bin", "HOME": tmp, "TMPDIR": tmp,
           "ELAN_HOME": envdir + "/elan", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
    print("Independent negation check only. No official verdict.", flush=True)
    print("not_" + dual.split("theorem not_")[1].split(" := by")[0], flush=True)
    proc = subprocess.run(["lake", "comparator", "--config=dual.json"], cwd=work,
                          env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=1800)
    print(proc.stdout.replace(tmp, "<temp>"))
    print("Comparator exit code", proc.returncode)
    sys.exit(proc.returncode)

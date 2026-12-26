# PC-707 · Spiral sinks refute the registered nowhere-density assertion

**Answer to the V1 formulation: no.** On a closed planar disk there is a nonempty open family in the prescribed C² topology with a dense subset of exceptional maps. Every map in that subset has a point attractor and an almost-everywhere common spectrum. For half the visits as the coverage threshold, the minimum number of cells fails to stabilize at arbitrarily fine meshes on a positive-area set of starting points.

[Proof](Proof.md) gives the argument and discusses the distinction from a dimension computed from an invariant measure. [Solution.lean](submission/Solution.lean) contains the task definitions and proves `not_kaplanYorke_exceptional_nowhereDense`. It imports only Mathlib. The local proof does not assume the original claim or depend on a challenge module.

## Checks

* [Lean 4.35.0 audit](local_checks.txt) records the source digest and dependencies of all 112 theorems. The final negation uses only `propext`, `Classical.choice` and `Quot.sound`.
* [Official local verdict](check_output.txt) is **invalid, 0/1**. The sole registered target asserts the positive direction. Its export from the submission exited with code 134. This repository makes no claim of a score or official acceptance.
* [Independent comparison](negation_output.txt) passed for the negative direction with exit code 0. [The script](compare_negation.py) verifies the input hash and the unchanged definition prefix, then constructs the negation of the original universally quantified declaration as a reference statement in a temporary project. Only the reference statement is a placeholder. It runs the stock comparator on the same submission with the package's permitted axioms. This is a separate test, outside the official scoring process.

## Reproduction

Use the Lean environment from the [PC-000707 package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/58f3f01a62c5abefba22238e72298ce5eda28832/tasks/PC-000707), including the prebuilt dependencies under `/opt/lean-env`. Run from this repository and set `TASK` to the absolute path to that task directory. The first check reproduces the official test. The second is independent. The remaining commands compile the file and list the dependencies.

```bash
python3 -I "$TASK/tests/verifier/check.py" "$PWD/submission"
python3 -I compare_negation.py "$TASK"
export PATH="/opt/lean-env/elan/toolchains/leanprover--lean4---v4.35.0/bin:/opt/lean-env/bin:$PATH"
export ELAN_HOME=/opt/lean-env/elan
d=$(mktemp -d)
cp "$TASK/tests/verifier/lean/"{lakefile.toml,lake-manifest.json,lean-toolchain} "$d/"
cp submission/Solution.lean AuditAll.lean "$d/"
cd "$d"
lean --version
sha256sum Solution.lean
lake env lean -o Solution.olean Solution.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean AuditAll.lean'
```

## Sources and provenance

[Physics Commons (OpenRSI-Physics), problem PC-707](https://openrsi.foundation/openrsi-physics/#commons/p/PC-707), from [OpenRSI-Physics, *Physics Commons: an open problem platform for physics* (2026)](https://openrsi.foundation/openrsi-physics/#commons). Original V1 definitions through `exceptionalMaps` are included as requested by the submission instructions. Copyright 2026 OpenRSI Foundation and Physics Commons contributors. [Task terms and attribution](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/blob/58f3f01a62c5abefba22238e72298ce5eda28832/LICENSE.md). Do not train or fine-tune models on the task, solutions or trajectories.

The mathematical source is [Frederickson, Kaplan, E. Yorke and J. Yorke (1983), Conjecture 2, p. 190](https://doi.org/10.1016/0022-0396(83)90011-6). See [Wang, Cao and Zhao (2024)](https://doi.org/10.1017/etds.2024.3) for the related Hausdorff-dimension result. See [the work log](log.md) and [redacted technical trace](trace/tools.jsonl) for the autonomous Codex run.

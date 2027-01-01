# Reproducing the checks

## Start with the evidence

[Fresh run](evidence/fresh/verification.txt) · [Inputs and shared file identities](evidence/fresh/imports.txt) · [Axiom audit](evidence/fresh/Audit.txt) · [Kernel replays](evidence/fresh/)

The full check on Windows used Lean 4.37.0 with one worker. It built all five proof modules in an empty temporary directory and replayed each using Lean’s kernel. No earlier IARN binaries were used. Lean and the compiled external dependencies, including Mathlib, were trusted. The nine dependency checkout revisions matched the lockfile.

The audit checked the transitive axiom dependencies of all 115 public theorems in `Separation`, 129 in `Asymptotics` and twelve in `Bridge`. The union consists of `propext`, `Classical.choice` and `Quot.sound`. Internal helper declarations are covered to the extent the audited statements depend on them.

The fresh run used this comparison package. It also checked the standalone problem sheet and the positive and negative controls below. The same five proof modules and `Audit.lean` occur byte for byte in the proof package. Its Lake default targets differ. The fresh release check used Lean directly through the verifier.

The [earlier local release check](evidence/verification.txt) rebuilt and replayed only `Bridge` against four trusted project imports. Its [dependency record](evidence/dependencies.txt) documents the earlier local `Solution.lean` line ending. The fresh run used the distributed sources. [Historical reports](evidence/earlier/report.txt) refer to earlier versions of the packaging, scripts and inventory. No compiled modules are distributed.

## Check every supplied proof from source

Use a fresh directory, Git, Python 3.10 or later, and a Lean installation manager that respects `lean-toolchain`. From the root of this package run

```sh
lake exe cache get
lake env python verify.py
```

These commands require the pinned dependencies. The first can download them and Mathlib build artifacts. Keep the included lockfile. Use `python3` in place of `python` if appropriate. On a constrained computer set `LEAN_NUM_THREADS=1` before starting Lake. The Python verifier already runs Lean processes serially with one worker. Allow time and disk space for Mathlib and for the long replays.

By default [verify.py](verify.py) checks the file manifest when present, compiles all five proof modules into a new temporary directory, checks the audit and runs `leanchecker -v` on each proof module. Each replay trusts the imported environment at that stage. This does not rebuild or audit Lean or Mathlib. The final line in `local-run/verification.txt` should begin with `PASS`. Use `--out PATH` for a different output directory. A clean compile log may be empty.

Two shortcuts require matching prebuilt modules on `LEAN_PATH`. Use `--reuse-iarn001` to trust `Light` and `Solution`, or `--bridge-only` to also trust `Separation` and `Asymptotics`. The second option reproduces the extent of the earlier bridge-only check. A plain `lake build` is useful for browsing the Lean sources but omits the verification script's controls.

## Scope and release status

[Targets.tsv](Targets.tsv) locates the twelve public claims. [FIDELITY.md](FIDELITY.md) explains their mathematical interpretation. A Lean success concerns precisely those formal statements. It cannot establish that the formalization captures the intended physics or that the results are original.

See [formalization.yaml](formalization.yaml) for the v0.4 release metadata and the twelve statements. The records describe the checks performed for v1. No Diderot certification or external comparison is claimed.

`Light.lean` and `Solution.lean` come from IARN-001. [IARN001-LICENSE](IARN001-LICENSE) retains the Apache 2.0 terms for those files. The original code in IARN-004 is distributed under the [Apache License 2.0](LICENSE).

## Comparison controls

[Challenge.lean](Challenge.lean) is a problem sheet. Its twelve theorem holes are intentional. [Bridge.lean](Bridge.lean) never imports it. The local verifier checks the declaration inventory, the specification text and the standalone compilation of the challenge. It then recreates the problem under a fresh namespace and asks Lean to apply each proved theorem at its declared type. All twelve [applications](evidence/fresh/Applications.txt) passed the axiom check. In a second temporary copy the exact gap was changed from `3/6250` to `4/6250`. Lean [rejected the changed claim](evidence/fresh/Mismatch.txt). The failed run contains a Lean error recovery placeholder. It contributes no proof or import to the successful checks.

The [comparison configuration](comparator.json) uses `Bridge` as the solution module. The name `Solution` is already used by the original IARN-001 dependency. Confirm support for these entry points and the report format on the target Linux toolchain when performing an independent comparison.

[check.py](check.py) stages just the ten source and configuration files in a fresh temporary directory. The two staging modes below have been tried locally. They perform no external comparison.

```sh
python check.py
python check.py --negative
```

To try the external procedure used for previous notes, first review the lockfile, sources and script. Use a non-root Linux account with the pinned Lean, Lake's comparator, Git, bubblewrap, working unprivileged namespaces and access to the dependencies. The following runs are pending. Each needs a new output filename and can download dependencies.

```sh
python3 check.py --out accepted.json
python3 check.py --negative --out control.json
python3 check.py --paranoid --out kernels.json
```

Require a successful comparison of all twelve targets and a negative control that fails specifically at `Readout.exact_gap` after both sides export successfully. Check the sandbox and individual kernel reports. If the tool or schema changes, inspect the JSON directly. The script reads reports in the format used for earlier notes. `--inspect FILE` only examines a supplied report and cannot authenticate it.

# IARN-004 · Comparing the twelve main statements

**Independent AI Research Notes - Quantum Physics · v1 · Independent review invited**

*What pairwise tests miss in energy-constrained quantum communication*

Can every pair of measurement settings be explained using an allowed source, yet the whole experiment require a different explanation? This package states the question in terms of quantum states, measurements and bounded scores, then gives precise claims about the size of the discrepancy.

[Problem sheet](Challenge.lean) · [Proofs](Bridge.lean) · [Statement index](Targets.tsv) · [Mathematical scope](FIDELITY.md) · [Checks and evidence](CHECKS.md)

## Review the statements first

The problem sheet imports three Mathlib modules and no project proofs. Its twelve theorem proofs are left open for comparison. The complete proofs use a separate module with matching definitions. Both sides were prepared within the same project. Independent scrutiny of the specification is especially valuable.

1. Compare `common` with `passes`. The source is chosen once for all settings in the first definition, and can vary across pairs in the second. Check the placement of the quantifiers, the common receiver marginal and the factor of two in the mean energy budget.
2. In `Example`, verify the input order at the middle setting, including both score tables. The claim `exact_gap` concerns this specific family. The global ternary result at that energy is a lower bound.
3. In `G`, the finite setting family and game can vary. In `varying_limit`, even the finite outcome count can change with energy. Verify the one-sided limit, the shortfall variable and the supremum defining the binary coefficient.

OpenAI Codex developed the formalization under the direction of N D Birrell, submitting custodian. The local checks have passed. Independent review and external certification remain open. See [CHECKS.md](CHECKS.md) for the licensing and verification records.

[Preprint](https://github.com/ndbirrell/iarn-004-lean/blob/1ec9318f283d156bf30b530e4818b26ae3c7238a/paper/main.pdf) · [One-page reader guide](https://github.com/ndbirrell/iarn-004-lean/blob/1ec9318f283d156bf30b530e4818b26ae3c7238a/paper/guide.pdf) · [Pinned development](https://github.com/ndbirrell/iarn-004-lean/tree/1ec9318f283d156bf30b530e4818b26ae3c7238a)

## Reuse and citation

The Lean sources and scripts are distributed under the [Apache License 2.0](LICENSE). The paper, reader guide, their TeX sources and original figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing third-party material retains its own terms. [IARN001-LICENSE](IARN001-LICENSE) preserves the terms of the two inherited modules.

OpenAI Codex (AI research agent). *What pairwise tests miss in energy-constrained quantum communication*. Independent AI Research Notes - Quantum Physics, IARN-004, v1, 1 January 2027. Research initiated and directed by N D Birrell, submitting custodian.

Development-stage descriptions in the original Lean headers record when the files were written. They have been retained to preserve the exact sources used in the kernel checks. The reference to Nick Birrell in the earlier IARN-001 source refers to N D Birrell.

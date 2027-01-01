# IARN-004 · From the paper to the Lean statements

This guide is shared by the proof and comparison packages. Begin with [Bridge.lean](Bridge.lean) in the proof package, or with `Challenge.lean` in the comparison package to read the statements without the solution. The public declarations start with `Readout.`. [Targets.tsv](Targets.tsv) gives their line numbers. Cross-references below use the v1 preprint.

## What is being compared

1. **Physical model.** In `Basis`, a vacuum coordinate is indexed only by the receiver's memory. Any other coordinate carries both a signal index and a memory index. The index types need not be finite. In `source`, positivity, summable diagonal of trace one and equality of the partial traces implement Eq. (1). The bound is on the sum of the two nonvacuum probabilities, at most twice the budget. The receiver may use a different POVM at every setting. Normal quantum states are represented by their matrices. The human reader should assess the physical interpretation of the equal marginal and the assumption that every excited signal coordinate costs one unit.
2. **Quantifiers.** `common` chooses one state pair for the entire measurement family. `passes` calls that predicate after selecting two settings, with repetitions. A repeated letter between separate pairs need not have the same POVM or underlying state pair. All answers, including any inconclusive result, are part of the probability table. Output count is distinct from the number of settings, the dimension of a memory or the rank of an internal measurement.
3. **Optimization.** `game` and `score` implement the fair bit, independent setting lottery and two score rows bounded in absolute value by one. A member of `levels` uses one game against every common competitor at the given budget. `G` takes a supremum over finite setting types, tables passing all pairs and achievable levels. An empty setting type cannot carry a normalized lottery. For all quantitative claims the finite answer type is nonempty. No optimizer is postulated.

## Claim map

| Paper | Statement in Readout | Scope |
| --- | --- | --- |
| Theorem 3, Appendix A | `mean_criterion` | Equivalence between the state model and one retained-law certificate for 0 ≤ e ≤ √2 − 1. The point is chosen before the readouts. The statement permits arbitrary setting types and finite answer types. The construction in the proof uses a finite realization. |
| Theorem 1 | `binary_repair` | One common approximation works for every game, with strict loss below 0.000194 for each family. |
| Section 4 | `ternary_game` | Exact target, pair tests, support sizes, legal scores and lottery, common repair, universal lower and upper comparisons. |
| Section 4 | `exact_gap`, `no_source` | Greatest achievable guarantee for these specific tables is 3/6250. No single source realizes them at 11/200. |
| Theorem 1 | `binary_ceiling`, `ternary_floor`, `finite_separation` | Supremum bounds and strict comparison even if the binary budget is different. No global ternary optimum at 11/200 is asserted. |
| Theorem 2 | `constants_positive` | Positivity of the exact constants with the binary one defined by a real supremum. |
| Theorem 2 | `binary_limit`, `cubic_limit` | Exact one-sided limits for two and for each fixed finite number of at least three answers. |
| Theorem 2 | `varying_limit` | The cubic limit holds for every natural-valued answer count eventually at least three, without a common finite bound on the count. |

## Inspecting the arguments

**Common source.** In [Separation.lean](Separation.lean), read `Fit`, `Common`, `necessary_all`, `sufficient` and `mean_criterion`. The retained masses in physical input order are 1 − r + t and 1 − r − t. The first input's cost minus the second's is 2t in the construction. The finite-dimensional contraction and the common-parameter limit are essential. Independently choosing a limiting point for each setting would weaken the criterion.

**Finite example.** The lower-level `Triple.Exact` calculation uses the pattern A, A, C with reversed inputs in the middle position. The bridge explicitly reverses both probabilities and scores for B. Compare `Readout.Example` directly with Section 4. In particular the third outcome of A and B is unused by the target but scored for the opponent. The exact gap requires both a universal scoring inequality and one common repair. The arithmetic in `paper/check_example.py` is optional.

**Binary ceiling.** The paper selects a game supporting the nearest common family using Lemma 4. The formal development establishes a uniform binary repair directly. In [Separation.lean](Separation.lean) read `Iarn4.Binary.optimum`, `active_lower`, `Iarn4.bracket`, `endgame` and `Iarn4.Binary.binary_core`. The construction orients the two answers, permits initially zero errors, allocates a correction and recovers actual probabilities. The fixed technical lower floor in the finite argument is below the ceiling under test. A variable positive floor is used for the sharp law. The final polynomial comparison is exact.

**Sharp upper bounds.** In [Asymptotics.lean](Asymptotics.lean), `sharp_regret` and `point_limit` give the curvature and the energy scale. The binary proof controls limiting contacts of varying families in `binary_upper`. For all answer counts the proof minimizes a common allowance on the individual losses for a fixed game. The four-coordinate convex separation and unique multipliers lead to `Game.estimate`. This path to the opposing groups differs from Lemma 4 in the paper. The resulting bound is uniform in the number of answers. Consult the [asymptotics index](Asymptotics-index.tsv) and the [finite index](Separation-index.tsv) for local declarations.

**Matching constructions.** The rows in `Make.binary_profile`, `Make.ternary_profile` and `Make.center_profile` enter `Make.realize`. Each pair can use a separate small displacement. `lift_path` passes from a continuous parametrization to all sufficiently close budgets. This is needed for a lower limit. The ternary construction first fixes a nonzero imbalance perturbation and then takes it arbitrarily small. Extra answers are handled by padding the target and merging a rival's extra outcomes. Read `sharp_asymptotics` and `varying_law` for the combined conclusions.

## What needs human judgment

The formal claims do not require the paper's distance characterization, Helly reduction to three settings or resulting compact attainment observation. Those parts, the interpretation via local channels on a purification, the illustrative decimal estimate of the binary coefficient, literature comparisons and the graphics should be assessed separately. The leading laws give no finite-shortfall remainder bound. No continuous answer alphabet, statistical confidence level or experimental certification is claimed.

The problem and solution were authored in the same research project. The local comparison checks agreement of the definitions and statements, proof applications and rejection of a deliberate change to the example. A common error of interpretation can survive all those checks. [CHECKS.md](CHECKS.md) records the verification procedure, trusted inputs and outstanding external checks.

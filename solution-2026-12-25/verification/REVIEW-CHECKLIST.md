# MAIS-O35 — independent review map

Target: [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md), [MAIS-A2, Problem 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex). Please evaluate the mathematical claim independently of the Lean result. This is a review map, not a certification.

## Check the statement before the proof

| Original requirement | Formal declaration to inspect |
| --- | --- |
| Two binary variables, either graph, three true CPT entries with margin | `NativeCore.lean`: `Graph`, `Model`, `admissible` |
| Known bounded utility with the prescribed gap margins | `NativeModel.lean`: `Utility`, `gap`, `utilityAdmissible` |
| All 16 intervention profiles, rational mixtures, parent/child semantics | `NativeCore.lean`: `Op`, `score`, `Query`, `queryScore` |
| One fixed legal stochastic response family and independent flips | `NativeModel.lean`: `World`, `World.observed`, `World.legal_observed_interval` |
| One physical graph/parameter estimate; expected maximum loss | `NativeCore.lean`: `Report`, `physicalLoss`; `NativePolicy.lean`: `nativeReportLoss`, `nativeExpectedRisk` |
| All adaptive privately randomized policies with hard read cap | `NativePolicy.lean`: `NativePurePolicy`, `NativePolicy`, `nativeFeasible` |
| Arbitrary compact locus under the stipulated O34 regularity | `O35Main.lean`: `native_O35_main`; `O35Diameter.lean`: `native_outer_diameter_matching`; `O34Bridge.lean`: `O34Local` |

Check whether the original report domain imposes any margins on the *estimate* (not just the true model). Confirm that the original ambient O34 radius hypothesis implies the restricted pairwise condition used here. Explain why the probability measure over full trees is equivalent to observable randomized policies, with private idle coins and no extra reads or world knowledge.

## Check the mathematical argument

1. **Floor and crossover.** Inspect `FiberAmbiguity.lean` and `FloorTransition.lean`. Does full-menu compatibility give the stated same-graph half-diameter and mixed-graph floor, and does strict positive slack suffice for finite budget? Does the positive-regret characterization distinguish feasibility at equality from strictly above the floor?
2. **Lower bound.** `MatchingAcquisition.lean`: `native_price_converse`. From an arbitrary admissible adaptive policy, check the construction of a common coercive query gauge and controlled path of clock length at most four times the cap. The adversary is a whole persistent legal table, not independent choices conditional on observed history.
3. **Upper bound.** `ControlledPath.lean`: `NativeControlledPath.bin_compiles`; `MatchingAcquisition.lean`: `native_price_achievability`, `native_matching_acquisition`; `NativePolicy.lean`: `native_uniform_tight_limit`. Check the local inequality, clock partition, idle convention, terminal loss and finite-world-to-one-uniform-policy compactness transfer. Verify the bound uses the same target, not a larger tolerance.
4. **Outer/statistical order and noise.** `O35Diameter.lean`: `native_outer_diameter_matching`; `RateUpper.lean`, `RateLower.lean`; `ShannonCounterexample.lean`: `native_shannon_multiplier_counterexample`. Check the parameter range and noise dependence separately from the inner crossover, including the case of finite or degenerate loci.
5. **Computability, if desired.** `SequenceExact.lean`: `native_sequence_exact`; `SequenceGrid.lean`: `native_finite_sequence_accuracy`, `native_exact_target_sequence_family`. Verify full-table approximation and finite exact-target compiler hypotheses. This is supplementary to the main matching theorem and does not claim practical polynomial complexity.

## The substantive referee question

The near-floor result is a variational characterization using controlled homogeneous physical Bayes-risk paths, not a universal elementary expression in excess error. Is its independent definition and two-sided constant-factor read budget sufficient to determine the crossover asked for in Problem 5.3? If not, which additional *originally stated* requirement is missing? The source-only rebuild and alternate kernel checks test proof acceptance, not this judgment.

The empirical companion is a separate computational result; its chosen legal adversarial baseline is not itself an unrestricted minimax computation. The proposal is not peer reviewed.

# MAIS-O35: recovery on arbitrary compact loci

**New to this work? Read [START-HERE.md](START-HERE.md) first** for the problem, motivation, proof walkthrough, file guide, workbench and reproduction steps.

Candidate solution to [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/open-problems/MAIS-O35.md), [A2, Problem 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/agendas/A2/MAIS-A2.tex). Discussion: [issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51).

## The central theorem

At every finitely attainable target, the candidate matching acquisition theorem gives:

$$
\frac{A(\varepsilon)}4 \le N(\varepsilon,\delta) \le \lceil 2A(\varepsilon)\rceil+1.
$$

Here $N(\varepsilon,\delta)$ (written $N^*(\varepsilon)$ in the proof, with corruption $\zeta$ and the public locus fixed) is the fewest reads needed to guarantee expected physical error at most $\varepsilon$, and $A(\varepsilon)$ is the public acquisition price defined by the geometry of physical reports and the evolution of evidence under legal queries.

**In plain English:** no strategy can achieve that target with fewer than one-quarter of the acquisition price, while one observable adaptive strategy achieves it in at most twice the price, rounded up, plus one read. Zero reads are decided separately by the no-read radius. For positive optimal caps the uniform comparison is $N\asymp 1+A$, with absolute constants.

If two causal models admit the same regret-bounded response family, observations alone cannot distinguish them. This note addresses the read budget needed to approach the resulting ambiguity floor. More generally, the result distinguishes uncertainty that additional observations can reduce from ambiguity that no amount of observation can resolve.

![For a compatible same-graph pair, a common response table produces identical transcript and report laws, so the worst expected loss is at least half the physical distance.](figures/ambiguity-floor.png)

[Exact 3D native report geometry](figures/native-report-geometry.png).

The [notation crosswalk in the solution note](docs/solution.md#notation-and-connection-to-mais-a2) identifies each shorthand with the original symbols of A2, including $\mathcal{M}_2(\lambda)$, $\sigma$, $\Delta_M(\sigma)$, $\Pi$, $e(M;\widehat G,\widehat\theta)$, and $r_M(\delta)$.

It retains both causal graphs, the original compact-locus hypothesis, rational mixtures of all sixteen intervention profiles, persistent legal response tables, independent flip noise, one physical graph/parameter report and expected joint MAX loss. It gives explicit matching orders for $0<\varepsilon\le D_{\rm diam}/32$ and $\varepsilon\ge C_K\delta$, including zero regret, identifies the exact ambiguity floor, and refutes the proposed sharp Shannon-capacity multiplier. The near-floor characterization is variational; [Example 3.7](docs/solution.md#3-a-local-acquisition-price-and-matching-bounds) illustrates why equal positive floors and noise need not imply the same read order. The example is an elementary argument, not an additional Lean declaration.

## Read and review

- [Solution note (Markdown)](docs/solution.md) and [PDF](docs/solution.pdf), with [PDF build instructions](docs/PDF-BUILD.md), [research context](docs/RESEARCH-CONTEXT.md) and [24 scholarly and project references](docs/solution.md#references).
- [Response to AI-assisted referee audit](verification/REVIEW-RESPONSE.md).
- [Independent mathematical review map](verification/REVIEW-CHECKLIST.md).
- [Lean sources](source/), with [source entry points and build order](source/README-Lean-v7.md).
- [Machine verification results and reproduction instructions](verification/INDEPENDENT-VERIFICATION.md).
- [Computational companion](empirical/README.md) ([regret-bound recovery curves](figures/empirical-regret.png), [Boltzmann recovery curves](figures/empirical-boltzmann.png)): 1,000 sampled models, 330 condition-budget combinations, all eleven prescribed read caps and three noise levels. A fixed regret-legal adversarial baseline is used; it is not a minimax computation. A supplementary [0–25% noise sweep](empirical/README.md#supplementary-noise-sweep) includes 2,860 conditions and measured 3D surfaces, with the original noise settings highlighted. All 2,860 rows and 520 fitted records reproduced exactly on a separate Linux run; the three 3D figures reproduced pixel-for-pixel (PNG) and byte-for-byte (SVG).

## Interactive workbench

Download and open [standalone.html](workbench/standalone.html) in a modern browser, with no installation or network connection. Explore the complete measured noise sweep, enter finite admissible loci and exact legal queries, compute ambiguity floors and certify the expected risk of a specified threshold policy, or replay the native estimator with different settings. See [workbench documentation](workbench/README.md) for scope and tests; this is not a general numerical optimizer of the unrestricted variational price.

## Formalization

| Declaration | Module |
| --- | --- |
| `native_O35_main` | [O35Main.lean](source/O35Main.lean) |
| `native_matching_acquisition` | [MatchingAcquisition.lean](source/MatchingAcquisition.lean) |
| `native_outer_diameter_matching` | [O35Diameter.lean](source/O35Diameter.lean) |
| `native_shannon_multiplier_counterexample` | [ShannonCounterexample.lean](source/ShannonCounterexample.lean) |
| `native_finite_LP_accuracy` | [GridLP.lean](source/GridLP.lean) |
| `native_finite_sequence_accuracy` | [SequenceGrid.lean](source/SequenceGrid.lean) |
| `native_sequence_exact` | [SequenceExact.lean](source/SequenceExact.lean) |
| `native_exact_target_sequence_family` | [SequenceGrid.lean](source/SequenceGrid.lean) |

The 95-module source was cleanly rebuilt in Linux. A fresh Lean kernel replay and the Lean4Lean check of the exported dependencies of all 439 named declarations passed. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The verification instructions distinguish reproducing the proofs from checking the stored receipts. No peer review or acceptance by MAIS is claimed.

## Reproduce

From the candidate directory:

```sh
sha256sum -c SHA256SUMS
python3 verification/verify_receipts.py
node verification/verify_crossover_example.cjs
(cd empirical && node run.cjs > /tmp/o35-reproduced-results.json && cmp results.json /tmp/o35-reproduced-results.json)
```

For a fresh proof rebuild, follow [verification/INDEPENDENT-VERIFICATION.md](verification/INDEPENDENT-VERIFICATION.md). The pinned source archive is provided to preserve the exact proof bytes, including the historical source README. The large proof export can be regenerated and is not stored in Git.

## Submission format

Prepared against the MAIS [house style](https://github.com/Math-for-AI-Safety/MAIS/blob/main/STYLE.md) and [solution submission guide](https://github.com/Math-for-AI-Safety/MAIS/blob/main/contributing/solutions.md): original issue #51, Markdown and PDF proof, named formal declarations, replay commands, identified empirical work, and AI-assistance disclosure. The separate workbench, figures and newcomer guide are supporting material.

## Provenance and status

Benjamin Haslam, with primary AI-assisted mathematical research, drafting, testing and formalization by his personal OpenAI Dot agent. See [PROVENANCE.md](PROVENANCE.md) for the supporting models, software and compute resources. The note builds on the [overlap analysis in issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) and acknowledges the prior zero-regret results discussed in [issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51). This is a candidate for review, not a claimed accepted resolution. The central referee question is whether the variational characterization answers the intended positive-regret crossover in Problem 5.3.

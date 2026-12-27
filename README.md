# MAIS-O35: recovery on arbitrary compact loci

Candidate solution to [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/open-problems/MAIS-O35.md), A2 Problem 5.3, by Benjamin Haslam, with primary AI-assisted research by his personal OpenAI Dot agent. [Discussion and review](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-8085106217).

**New to O35? [Start here](solution-2026-12-25/START-HERE.md).**

As in Problem 5.3, the compact locus satisfies the uniform O34 regularity condition $r_M(\delta)\le L\delta$ for all sufficiently small positive $\delta$.

At every finitely attainable target, the candidate theorem gives:

$$
\frac{A(\varepsilon)}{4} \le N(\varepsilon,\delta) \le \lceil 2A(\varepsilon)\rceil+1.
$$

The acquisition price measures the evidence needed to achieve a target physical recovery error. See the [formal theorem](solution-2026-12-25/source/O35Main.lean#L74-L95).

The explicit rates match up to locus-dependent constants at zero regret and at positive regret when $0<\varepsilon\le D_{\rm diam}/32$ and $\varepsilon\ge C_K\delta$. The sufficient constant $C_K$ is very conservative (exceeding $10^6$), so this explicit positive-regret rate applies only at very small regret. The near-floor characterization is variational; whether this fully resolves the intended rate question remains subject to independent mathematical review.

## Find what you need

| Material | Purpose |
| --- | --- |
| [Start here](solution-2026-12-25/START-HERE.md) | Problem, notation, motivation and proof walkthrough. |
| [Proof (PDF)](solution-2026-12-25/docs/solution.pdf) · [Markdown](solution-2026-12-25/docs/solution.md) | Full mathematical argument and references. |
| [Lean source](solution-2026-12-25/source/README-Lean-v7.md) | Formal statement, declarations and build order. |
| [Machine verification](solution-2026-12-25/verification/INDEPENDENT-VERIFICATION.md) · [Review checklist](solution-2026-12-25/verification/REVIEW-CHECKLIST.md) | Reproduce kernel checks and independently scrutinize the proof. |
| [Empirical study](solution-2026-12-25/empirical/README.md) | Reproduce the 1,000-model experiments and noise sweep. |
| [Figures](solution-2026-12-25/figures/README.md) | Geometry, recovery curves and noise surfaces. |
| [Interactive workbench](solution-2026-12-25/workbench/README.md) | Run finite-locus diagnostics offline; not a general minimax solver. |
| [Provenance](solution-2026-12-25/PROVENANCE.md) | Authorship, AI assistance, methods and compute. |
| [Checksums](solution-2026-12-25/SHA256SUMS) | Verify the released files. |

The [immutable December 25 release](https://github.com/humanaiconvention/MAIS-O35/tree/4d2681a8bb3558d3edf488c5514593e56546c8e5/solution-2026-12-25) contains the complete verified package. The earlier [scalar-capacity counterexample](scalar-capacity-counterexample.md) is retained separately.

This is a candidate for review, not an accepted resolution. The empirical results and machine verification support scrutiny; they do not replace mathematical review of the original problem.

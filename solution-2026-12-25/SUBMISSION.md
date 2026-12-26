## MAIS-O35: recovery on arbitrary compact loci

If two causal models admit the same regret-bounded response family, no number of sampled actions will distinguish them. How many additional observations are needed to approach the resulting error floor?

Building on the overlap analysis in #4, and acknowledging Seinari’s zero-regret exponent, regret-floor, compact-target finite-matrix and two-point results in this thread, I propose a candidate solution to Problem 5.3, with the near-floor crossover characterized variationally. Whether that characterization fully satisfies the intended rate question remains subject to independent mathematical review.

At every finitely attainable target, the central result is:

```math
\frac{A(\varepsilon)}4 \le N(\varepsilon,\delta) \le \lceil 2A(\varepsilon)\rceil+1.
```

Here $N(\varepsilon,\delta)$ (written $N^*(\varepsilon)$ in the proof, with corruption $\zeta$ and the public locus fixed) is the fewest reads needed to guarantee expected physical error at most $\varepsilon$, and $A(\varepsilon)$ is the public acquisition price. Zero reads are decided separately by the no-read radius. For positive optimal budgets, $N\asymp 1+A$, with absolute constants; the displayed bound includes rounding and an additive read. Some additive allowance is necessary for a uniform multiplicative comparison of positive optimal caps.

The principal results are:

1. **Ambiguity floor.** We identify the exact irreducible error for arbitrary admissible compact loci, including cases where compatible models have different causal graphs. No policy can achieve a lower risk, and every strictly higher target is attainable with a finite read budget.
2. **Matching acquisition bounds.** The acquisition price uses physical Bayes-risk geometry and the evolution of evidence under legal queries. The upper bound establishes existence of one observable adaptive policy by compactness; the lower bound applies to every adaptive randomized policy. Both retain the original rational intervention menu, persistent regret-bounded response families, independent response flips, one physical report, expected joint maximum loss and deterministic read cap.
3. **Sampling and noise.** We obtain explicit matching rates at zero regret and away from the positive-regret ambiguity floor. We also give a native counterexample to the proposed sharp Shannon-capacity multiplier. Explicit rates hold for $0<\varepsilon\le D_{\rm diam}/32$ and $\varepsilon\ge C_K\delta$ (where $D_{\rm diam}$ is the physical diameter); in the inner band $F(\delta)<\varepsilon<C_K\delta$, the matching characterization is variational rather than a closed-form continuum asymptotic in $x=\varepsilon-F(\delta)$. An explicit pair of compact scalar loci with the same positive floor distinguishes zero-read recovery from logarithmic acquisition cost.

The accompanying repository contains a [START-HERE guide](START-HERE.md), the proof ([Markdown](docs/solution.md), [PDF](docs/solution.pdf)), a bibliography of direct antecedents and related methods, a Lean formalization, [machine-verification evidence](verification/INDEPENDENT-VERIFICATION.md), a reproducible 1,000-model computational study and an interactive offline workbench.

All 95 Lean modules and 439 named declaration checks passed a clean Linux rebuild and fresh aggregate Lean kernel replay. Lean4Lean also checked the exported dependency closure of those 439 declarations, with only the three standard axioms. Credit: Benjamin Haslam, with my personal OpenAI Dot agent performing the primary AI-assisted mathematical research, drafting, testing and Lean formalization under my direction. Author-reported supporting systems included GPT-6.3-Astra, Google Antigravity (Helium, Neon and Gemini Carbon High), Anthropic Claude Opus, MathVision and Wolfram. The [research provenance and hardware record](PROVENANCE.md) details their reported roles and workstation specifications.

I welcome independent mathematical scrutiny, particularly of whether the variational characterization fully resolves the intended positive-regret crossover. I offer this as a candidate solution, not a claim of peer-reviewed resolution.

A personal note: I am not a mathematician. I have come to this work because I believe the problems facing AI safety are among the most important problems we can be working on, and I want to contribute where I can. I sincerely hope this is useful.

Merry Christmas.


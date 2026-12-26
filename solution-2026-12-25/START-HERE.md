# Start here: MAIS-O35

**A candidate solution, with a mathematical proof, machine-checked formalization, reproducible experiments and an interactive workbench.**

This is a guided introduction for readers new to O35. The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/open-problems/MAIS-O35.md) and [Agenda A2, Problem 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/agendas/A2/MAIS-A2.tex) are the specification. The complete mathematical argument is in [solution.md](docs/solution.md) ([PDF](docs/solution.pdf)). This guide explains what the argument does and how to check it; it is not a substitute for the complete proof.

## The central theorem

At every finitely attainable expected-error target:

$$
\frac{A(\varepsilon)}4 \le N(\varepsilon,\delta) \le \lceil 2A(\varepsilon)\rceil+1.
$$

Here $N(\varepsilon,\delta)$ (written $N^*(\varepsilon)$ in the proof, with corruption $\zeta$ and the public locus fixed) is the fewest reads needed to guarantee expected physical error at most $\varepsilon$, and $A(\varepsilon)$ is the public acquisition price defined by the geometry of physical reports and the evolution of evidence under legal queries.

**In plain English:** no strategy can achieve that target with fewer than one-quarter of the acquisition price, while one observable adaptive strategy achieves it in at most twice the price, rounded up, plus one read. Zero reads are decided separately by the no-read radius. For positive optimal caps the uniform comparison is $N\asymp 1+A$, with absolute constants.

The PDF can be rebuilt from the Markdown with [these instructions](docs/PDF-BUILD.md). The manuscript includes [24 references](docs/solution.md#references), distinguishing direct antecedents, relevant statistical literature, mathematical tools and formal verification. See also [selected exploratory literature](docs/RESEARCH-CONTEXT.md).

## 1. What problem are we trying to solve?

Suppose a decision-maker acts in an environment containing two binary variables, X and Y. We know the decision-maker's utility function, but we do not know the direction of causation (X causes Y, or Y causes X), or the three probabilities specifying the underlying causal model.

We cannot directly inspect the model or ask the decision-maker for its probabilities. We can change the situation and observe its binary action. For each variable we can leave it alone, flip it, or set it to zero or one. These choices give 16 intervention profiles. We may also choose rational mixtures of these profiles.

Three complications make the inverse problem difficult:

- The decision-maker may be imperfect. Its action distribution may lose up to a specified amount of expected utility, called regret.
- Each sampled action bit is independently flipped with probability $\zeta$.
- The analyst has a fixed maximum number of reads and must produce one graph and one physical probability triple.

The question is how many reads are needed to achieve a specified expected recovery error, with a guarantee against **every** admissible model and persistent legal response family, and what lower bound applies to **every** adaptive randomized method.

The specification allows arbitrary public compact loci, meaning closed, bounded collections of possible models with the stated regularity conditions. We are not allowed to replace the unknown model with a convenient sample set in the general proof.

More precisely, for the given margin $0<\lambda<1/2$, true probabilities lie in $[\lambda,1-\lambda]$, the edge-strength difference is at least $\lambda$, and the fixed utility gap has both signs, magnitude at least $\lambda$, and sensitivity to both variables. The original O34 premise bounds the ambient compatibility radius by $r_M(\delta)\le L\delta$ uniformly for sufficiently small positive regret. See the original problem for the full statement.

## 2. Why this matters for AI safety

Behavior is often the evidence available to an observer of an intelligent system. A system may make mistakes, observations may be noisy, and distinct internal explanations may be consistent with the same external behavior.

O35 isolates a small but mathematically precise version of that difficulty. It asks how much of the causal structure behind decisions can be recovered from interventions and sampled actions, when neither perfect decision-making nor perfect observation is assumed. A useful guarantee distinguishes uncertainty that evidence can reduce from ambiguity that no amount of the permitted evidence can resolve.

This is not a proposed solution to all of AI alignment or interpretability. Its value is a rigorous account of what can and cannot be learned in this constrained inference problem.

## 3. The model and notation

| Symbol | Meaning |
| --- | --- |
| $K$ | The public compact set of admissible causal models. |
| $M=(G,\theta_M)$ | The unknown graph and its three true probability parameters; shortened to $\theta$ in the proof. |
| $\sigma$ (proof: $q$) | A rational mixture of the 16 intervention profiles. |
| $\Delta_M(\sigma)$ (proof: $s_\theta(q)$) | Expected utility of action 1 minus that of action 0 under this intervention. |
| $\delta$ | Maximum allowed clean expected regret. |
| $\zeta$ | Independent probability of a flipped observed action, $0\le\zeta<1/2$. |
| $N$ | Deterministic maximum number of actual reads; $N(\varepsilon,\delta)$ is the optimal such cap. |
| $\varepsilon$ | Target worst-case expected physical loss. |
| $F$ | Irreducible ambiguity floor for the given locus and regret. |
| $x=\varepsilon-F$ | Excess error permitted above that floor. |

For a positive score $s$, a decision-maker choosing action 1 with probability $p$ incurs regret $(1-p)s$; for negative $s$ it incurs regret $p(-s)$. Thus its legal probabilities form an interval $I_\theta(q)$. Noise maps the interval to $J_\theta(q)=\zeta+(1-2\zeta)I_\theta(q)$.

Nature fixes the truth **and one entire legal response table** before the analyst's private randomization. Every query yields a fresh Bernoulli observation from that table with independent flip noise. The analyst can adapt later queries to the actual observed history but does not know the table.

A report's loss is 1 if its graph is wrong; otherwise it is the maximum absolute difference of the three probability coordinates. Write that physical loss as $d(\theta,y)$. The minimax risk $R_N$ is the infimum over policies with cap $N$ of their worst expected $d(\theta,Y)$ over the legal worlds. $N^*(\varepsilon)$ is the least cap that can **attain** the target. The difference between infimum and attainment matters. In A2 notation, the analyst outputs $(\widehat G,\widehat\theta)$, the error is $e(M;\widehat G,\widehat\theta)$, and the adversary commits to $\Pi=(\pi_\sigma)_\sigma$. The proof uses $y$, $d(\theta,y)$ and a complete probability table as shorthand. The forward graph has parameters $(a,b_0,b_1)$, the reverse graph $(b,a_0,a_1)$. The proof note contains the full notation crosswalk, including the distinction between A2’s identified-set radius $r_M(\delta)$ and the minimax ambiguity floor $F$.

## 4. The solution in one picture

![Two native models with one common legal response table; the common report face attains their same-graph ambiguity floor.](figures/native-report-geometry.png)

If two truths admit the same complete table, every adaptive policy sees the same distribution of observations in both worlds. More reads cannot distinguish those worlds. They may nevertheless admit a shared useful report.

For example, take two compatible models of the same graph with parameters $(.46,.25,.75)$ and $(.54,.25,.75)$. Their maximum-coordinate distance is .08. By the triangle inequality, for any randomized report with the same law in both worlds, at least one expected loss is at least .04. The midpoint $(.50,.25,.75)$ achieves .04 for both. More generally, the green face shown consists of all deterministic reports in both radius-.04 loss balls. The example's native full-menu compatibility is checked with exact rational arithmetic; see [figure details](figures/README.md).

The general solution first identifies the exact ambiguity floor. It then prices the *evidence needed to make a physical report*, rather than insisting on identifying every possible truth or pricing each direction of error separately.

The matching theorem stated at the top uses $A$, a public variational acquisition quantity. It is not defined as the optimal policy's read count. The upper bound constructs one observable adaptive policy; the lower bound applies to all unrestricted adaptive randomized policies. A finite price and finite feasibility are equivalent; zero reads are handled separately. Near the ambiguity floor the characterization is variational, not a universal elementary power law in $x$.

## 5. How the proof works

### Step 1: Find the exact ambiguity floor

For a fixed complete clean table $p$, let $S_p$ be the set of truths admitting it. The set is a compatibility fiber. Every member has the same observable distribution under a given policy, so the analyst must be able to share a report law across the fiber.

For each graph $g$, let $r_g$ be half the maximum-coordinate diameter of truths of that graph in the fiber. A conditional report at its coordinatewise midpoint attains this radius. If the fiber contains both graphs, the analyst must balance the probability $w_g$ of reporting each graph: the worst risk among truths of graph $g$ at the conditional center is $1-w_g(1-r_g)$, with $w_0+w_1=1$. Equalizing gives the exact mixed-graph radius

$$
R(S_p)=1-\frac{(1-r_0)(1-r_1)}{2-r_0-r_1}.
$$

With only one graph, use its radius alone. The floor is $F=\sup_p R(S_p)$. No policy can beat it. The proof also shows that every target strictly above $F$ is attainable: compactness of the legal world space yields a finite public collection of distinguishing coordinate tests and safe report laws. Sampling the finite panel to sufficient precision selects a safe law with appropriately small failure probability, using only observed data. Equality at $F$ is determined by the acquisition price.

See [Section 2 of the proof](docs/solution.md#2-exact-ambiguity-floor-and-physical-cone), including the exact physical report cone that combines all directions of error.

### Step 2: Express the value of evidence without committing to a particular policy

Consider any finite set of actual worlds (truths with complete legal tables). Assign nonnegative weights $z$ to the worlds. Let $B(z)$ be the smallest weighted expected physical loss achievable by stopping and reporting now.

An actual query $q$ splits those weights according to the two possible outcomes:

$$
z^0_w=z_w(1-\bar p_w(q)),\qquad z^1_w=z_w\bar p_w(q).
$$

Here $\bar p_w(q)$ denotes the observed, noise-corrupted response probability. This is a likelihood update; after normalization it is the usual Bayesian update, but the proof uses arbitrary weight vectors, not an assumed Bayesian prior. If $H$ is a candidate residual-loss surface, write $P_qH(z)=H(z^0)+H(z^1)$.

The price describes a path from the physical loss surface $B$ to the target plane through local inequalities involving these splits. An auxiliary zero-loss fair-bit world (weight $z_*$) and a positive query cost $c(q)$ with finite sublevel sets allow the proof to control the countably infinite rational menu. Set the target plane $E(z)=\varepsilon\sum_w z_w+z_*$. Define the local gain $D_q H=H-P_qH-c(q)z_*$. A path $H_t$ starts at $B$ and ends below $E$. Its nonnegative velocity $v_t=-\partial_t H_t$ and scalar control $\alpha_t\in[0,1]$ satisfy

$$
\sup_q\{D_q H_t(z)-(1-\alpha_t)P_q v_t(z)\}\ge\alpha_t v_t(z)
$$

at regular times for every nonnegative weight vector (including the idle fair-bit label with zero cost). The controls $V_\alpha(t),V_v(t)$ bound variation in $\alpha$ and truncated log-variation of $v$, respectively. The length is $T+V_\alpha(T)+V_v(T)$. $A(\varepsilon)$ is the infimum of feasible lengths for which one common cost function works across every finite legal world set. This is a geometric-statistical quantity, not a count of chosen policy trees.

The exact path conditions, including the variation controls and the local inequality, are stated in [Definition 3.1](docs/solution.md#3-a-local-acquisition-price-and-matching-bounds).

### Step 3: Show that no policy can acquire the evidence for substantially less

Start with any legal adaptive randomized policy admitting cap $N$. Under the auxiliary fair bits, its query occupations give one common coercive cost function. Finite-world Bayes envelopes at horizons $0,1,\ldots,N$ start at $B$ and end below the target plane.

Interpolate adjacent envelopes. The one-query recursion establishes the local path inequality; the time and variation clocks total at most $4N$. Therefore $A(\varepsilon)\le4N$. Because the policy was arbitrary, $A/4$ is an unrestricted adaptive lower bound. This includes private randomization, stopping, and every rational query.

### Step 4: Compile matching observable queries

The reverse argument starts with any feasible path of length $L$. Partition its cumulative control clock into increments of at most one half. On a short arc with gain $V=H_{t_0}-H_{t_1}$, the velocity-variation control gives $V\le (1-\Delta_\alpha)v_s/2$, where $\Delta_\alpha$ is the scalar-control oscillation. Applying the local inequality near the left or right endpoint then gives $\inf_q[c(q)z_*+P_qH_{t_0}(z)]\le H_{t_1}(z)$. This is the short-arc lemma: each nonempty part can be implemented by **one legal query**, up to arbitrarily small auxiliary approximation error. Composing these query operations gives depth at most $\lceil2L\rceil$ for each weighted finite-world problem.

A finite-world construction alone is not the general answer: the unknown truth cannot choose a policy. Nonnegative-prior separation, tightness of depth-capped tree laws under the coercive cost, and the compact finite-intersection argument produce a **single** policy law that satisfies every actual legal world, at the exact target. Each decision depends only on the observed history and private randomness.

Taking the infimum feasible length yields the advertised upper cap $\lceil2A\rceil+1$. Together with Step 3 this proves the matching variational result. The complete derivation is [Theorem 3.2 and Lemmas 3.3–3.6](docs/solution.md#3-a-local-acquisition-price-and-matching-bounds); checked declaration: [native_matching_acquisition](source/MatchingAcquisition.lean).

### Step 5: Make finite evaluation concrete

At positive regret, legal interval endpoints are Lipschitz in the score. Approximate public truths, rational query weights, and legal response probabilities by finite nets. Complete each grid table to a genuine persistent legal table on the entire menu. Couple the bit observations under nearby tables, accumulating an error at most proportional to the cap times the one-read discrepancy.

This produces explicit lower and upper error bars around a finite minimax linear program. The program's realization weights encode choices at observed label/bit histories; physical report feasibility at leaves is expressed with the joint report cone. It optimizes **all adaptive randomized policies on that finite bank**, not simply a set of fixed experiments. No hidden model selects a branch.

The exact-target refinement in the small-target, positive-regret, positive-noise regime uses three independent policy executions on the *same* persistent table to obtain strict risk slack, then searches dyadic finite LPs. Under the stated separation, effective-net and certified-arithmetic assumptions, the first successful dyadic test has cap at most six times the unrestricted optimum whenever that optimum is finite.

See [Section 4](docs/solution.md#4-finite-public-evaluation-of-the-full-positive-regret-risk), [SequenceExact.lean](source/SequenceExact.lean) and [SequenceGrid.lean](source/SequenceGrid.lean). The finite programs can be very large. The method does not promise polynomial running time or a simple closed-form near-floor rate.

### Step 6: Recover ordinary sampling rates and test the noise conjecture

For $0<\varepsilon\le D_{\rm diam}/32$ and $\varepsilon\ge C_K\delta$ (including zero regret), the proof yields explicit matching orders in the physical packing number and the two noise information scales:

- Channel capacity governs how broadly worlds must be distinguished.
- The binary testing affinity exponent governs how reliably distant worlds must be separated under expected physical loss.

The upper method uses ordered score comparisons, coarse-to-fine search, and one final physical projection; the lower uses likelihood moments and Hellinger affinity for unrestricted adaptive policies. [Section 5](docs/solution.md#5-explicit-zero-regret-and-outer-positive-regret-rate) states the precise regimes and constants.

The sharper conjecture that the exact noise slowdown equals the reciprocal Shannon capacity factor is false in a native admissible scalar locus at 20% noise. The proved noisy/noiseless asymptotic lower multiplier is about 4.2424, greater than the proposed 3.5962; see [Section 6](docs/solution.md#6-the-proposed-sharp-shannon-capacity-factor-is-false). This does not contradict the matching-order bounds up to constants.

## 6. What to open and what it demonstrates

| File or directory | Purpose |
| --- | --- |
| [README.md](README.md) | Repository overview, core results and navigation. |
| [SUBMISSION.md](SUBMISSION.md) | Proposed discussion text for the original MAIS issue. |
| [PROVENANCE.md](PROVENANCE.md) | Benjamin Haslam’s author credit, primary AI assistant, supporting research systems and author-reported compute details. |
| [docs/solution.md](docs/solution.md), [PDF](docs/solution.pdf) | The complete proof, including definitions, constants, scope and limitations. |
| [source/](source/) | All 95 sealed Lean modules; [build order](source/README-Lean-v7.md). |
| [archives/](archives/) | Identical source-only archive used for independent replay. |
| [verification/INDEPENDENT-VERIFICATION.md](verification/INDEPENDENT-VERIFICATION.md) | Pinned tool versions, exact source hash, proof-check receipts, fresh replay instructions. |
| [verification/REVIEW-CHECKLIST.md](verification/REVIEW-CHECKLIST.md) | A separate review map for a mathematician checking correspondence to the original problem and adequacy of the result. |
| [empirical/README.md](empirical/README.md) | The original 1,000-model computational project, definitions, settings, results and replication commands. |
| [empirical/run.cjs](empirical/run.cjs), [curves.csv](empirical/curves.csv) | Original experiment and actual 330 condition-budget results; not an optimal-policy proof. |
| [empirical/noise-sweep.cjs](empirical/noise-sweep.cjs), [noise-sweep-results.json](empirical/noise-sweep-results.json) | Supplementary experiment across 0–25% noise, all ten response families and eleven read caps; 2,860 condition-budget rows. |
| [empirical/replay_noise_sweep.py](empirical/replay_noise_sweep.py) | Independently replay the entire supplemental experiment and compare every row and fit. |
| [figures/README.md](figures/README.md) | Figure meanings, exact example checks and plotting commands; PNG and scalable SVG files. |
| [workbench/](workbench/) | Interactive offline experiments and explicitly scoped exact finite-locus calculations. Start with its README and open its HTML file. It does not replace the general proof or claim an efficient algorithm for arbitrary abstract compact loci. |
| [SHA256SUMS](SHA256SUMS) | Integrity manifest for the package. |

## 7. Reproduce it yourself

Download or clone the repository and enter this candidate solution directory. Nothing in this package requires a paid service or private data.

**A. Check the distributed files and recorded evidence.** On Linux, macOS with the relevant command-line tools, or Windows via WSL:

```sh
sha256sum -c SHA256SUMS
python3 verification/verify_receipts.py
python3 empirical/verify_noise_sweep.py
```

These verify stored bytes and receipts; checking receipts is not a fresh Lean proof verification.

**B. Run the experiments.** Install Node.js (the full Linux replay used v24.24.0) and Python 3.

```sh
(cd empirical && node run.cjs > /tmp/o35-results.json &&
 cmp results.json /tmp/o35-results.json)
python3 empirical/replay_noise_sweep.py --workers 6
```

The second command repeats 2,860,000 model runs and compares all 2,860 condition-budget rows and 520 fit records. All matched exactly on the independent Linux replay. Adjust the worker count to suit your machine. The three 3D figures (two noise surfaces and one report-geometry figure) reproduced pixel-for-pixel as PNG and byte-for-byte as SVG in the Linux replay; the Astra Windows review reported identical decoded PNG pixels, but differing SVG serialization. To regenerate the graphs, use Python with NumPy and Matplotlib 3.10.8:

```sh
python3 figures/make_figures.py
python3 figures/make_noise_figures.py
```

The original noise levels 0%, 5% and 20% are highlighted. Surface facets connect actual measured nodes; the 0% optimal estimator has a different algorithm and is shown separately. Different panels use different vertical scales. The experiments test a particular observable estimator and persistent response families; the legal adversarial baseline is not the unrestricted minimax optimizer.

**C. Explore the workbench.** Download and open the self-contained [standalone.html](workbench/standalone.html) or open the local [index.html](workbench/index.html) in a modern browser; the [workbench README](workbench/README.md) describes the controls, exact finite-instance certificate scope, tests and reproducibility. It permits inspecting the mechanics and comparing settings with the recorded experiments.

**D. Check the mathematical proof independently.** Begin with [the original specification](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/agendas/A2/MAIS-A2.tex), then [the written proof](docs/solution.md) and [review checklist](verification/REVIEW-CHECKLIST.md). Reconstruct the formal statement from the original requirements and compare it with [O35Main.lean](source/O35Main.lean), rather than relying on a successful compiler exit alone.

For a fresh machine check, follow [the complete pinned setup and replay instructions](verification/INDEPENDENT-VERIFICATION.md). They prepare a clean source directory, rebuild using Lean 4.33.0 and pinned Mathlib, rerun the fresh Lean kernel, and optionally export the proof dependency closure for checking with the separate Lean4Lean implementation. The archived checks succeeded for 95 modules and 439 named declarations, with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## 8. Status and the central question for reviewers

This package is offered as a candidate solution assessed against the original MAIS-O35 requirements, not an accepted or peer-reviewed resolution. The proof and the formal Lean declarations are distinct from the numerical experiments. Independent machine verification increases confidence in the stated formal results; it cannot by itself decide whether the statement fully captures the original question.

The most important question for mathematical reviewers is whether the matching variational characterization resolves the intended positive-regret crossover in Problem 5.3. The proof gives explicit matching outer rates and an exact-target matching variational law inside the crossover; it does not give a closed-form rate on all continuum geometries. Example 3.7 shows two compact scalar loci with the same positive floor, one needing zero reads and one needing logarithmically many as the target approaches that floor. The example is a separate elementary argument with exact rational checks, not a new Lean declaration. See the [response to the AI-assisted referee audit](verification/REVIEW-RESPONSE.md).

The contribution builds on the earlier [overlap analysis in issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) and acknowledges Seinari's zero-regret exponent, regret-floor, compact-target finite-matrix and two-point results in [issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51). It was developed with AI assistance. Independent mathematical scrutiny is welcome.

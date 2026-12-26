# Finite-sample recovery of two-variable causal models: a matching variational acquisition theorem
**Candidate solution to MAIS-O35. 25 December 2026. Not peer reviewed.**

**Benjamin Haslam**, with primary AI research assistance from his personal OpenAI Dot agent.

[Problem statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md) · [Agenda A2, Problem 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex).
 
## Abstract
We give a matching geometric characterization of the deterministic sampled-action budget at the exact target expected recovery loss, for both native two-variable causal directions, arbitrary public compact parameter loci satisfying the stated O34 regularity, arbitrary persistent regret-legal response tables, and independent response flips. The characterization uses local physical Bayes loss surfaces and has matching constructive and unrestricted adaptive bounds up to absolute constants. An independent finite-grid comparison evaluates the minimax risk curve to explicit additive precision when finite nets of the compact locus are available. We identify the exact irreducible ambiguity floor, including mixed graph fibers, prove explicit matching ordinary sampling rates at zero regret and away from that floor, and disprove the conjectured sharp Shannon-capacity multiplier. The near-floor matching characterization is variational rather than an elementary power law. The accompanying Lean formalization includes the exact-target floor and price result, the matching-order outer rate, and its covering, packing and noise bounds.


## Background and related work

The starting point is Levine's survey [1] and its A2 supplement [2, 3], motivated by Richens and Everitt's causal world-model recovery results [4] and the multi-step extension by Richens, Everitt and Abel [5]. We use the original causal semantics and study the finite-sample, regret-constrained version rather than exact access to policy probabilities.

This manuscript builds on Rob Sneiderman's overlap analysis of MAIS-O34 [6] and extends the earlier two-model and scalar noise studies in the author's O35 discussion [7]. Seinari's AI-assisted research group [8] gives the sharp zero-regret exponent and exact regret floor on the parity box, extensions to unknown graphs and positive regret, compact-target near-floor bounds, a finite-matrix crossover criterion and same-budget whole-target approximation (§12.3), and an exact solution of the earlier two-point question (§13). Our contribution is the matching arbitrary-compact-locus variational acquisition comparison and its physical sequence-form evaluation, not a claim of priority for finite reductions or compact-target crossover examples, or of a sharper parity-box exponent.

Noisy ordered search [9, 10] informed the sampling investigation. The present upper construction instead uses public, margin-certified ordered score comparisons and a separate reliability term, under a deterministic cap and a single persistent response table. Shannon's capacity [11] and the distinction between communication and parameter-estimation exponents [12] are relevant to the proposed multiplier in O35.

Partial identification [13, 14] and Stoye's exact finite-sample treatment-choice analysis [17] provide context for decisions made despite unresolved parameter uncertainty. Zhu, Shao, Liu and Hu [15] characterize a coupled frontier between sampling difficulty and residual ambiguity in reduced statistical experiments. Polyanskiy and Wu [16] use convex duality to relate testing lower bounds to estimator bias and variance. These two works were specifically examined during our investigation of joint risk and matching acquisition. Their experiments, observation models and hypotheses differ from O35; their quantitative conclusions are not invoked as lemmas here.

The proofs below use native physical loss and legal worlds; mathematical tools are cited at the relevant steps. This bibliography records direct antecedents, relevant research examined during development (including via research summaries), and the formal verification tools. It does not imply that all the papers were read in full or that every related result is a proof dependency.

## Notation and connection to MAIS-A2

We use the family $\mathcal{M}_2(\lambda)$ of Definition 5.1, with the same utility gap $g(x,y)=u(1,x,y)-u(0,x,y)$, regret $\delta$, and independent corruption level $\zeta$. Fix an admissible utility $u$, public compact locus $K\subseteq\mathcal{M}_2(\lambda)$, and $\delta,\zeta$. The graph-coordinate tuple is $(G_\to,a,b_0,b_1)$ for $X\to Y$, or $(G_\leftarrow,b,a_0,a_1)$ for $Y\to X$, in the agenda's notation.

The proof uses short names for repeatedly occurring objects. In terms of A2:

- $M=(G,\theta_M)$ is a true model; the proof denotes the whole model by $\theta$.
- A rational mixture $\sigma$ of the sixteen profiles is written $q$, and its behavioral transform $\Delta_M(\sigma)$ is written $s_\theta(q)$.
- $\Pi=(\pi_\sigma)_\sigma$ is a fixed admissible policy family. Its clean probabilities form the table $p$; the observed mean is $\zeta+(1-2\zeta)\pi_\sigma$. In likelihood recursions the response probability is the observed mean.
- The physical report $y$ is $(\widehat G,\widehat\theta)$; the original graph/MAX error $e(M;\widehat G,\widehat\theta)$ is written $d(\theta,y)$. The report itself is not a posterior over truths.
- The budget $N(\varepsilon,\delta)$ from Problem 5.3, with corruption $\zeta$ and the public data fixed, is written $N^*(\varepsilon)$. Thus the central bound in the agenda's notation is
  $$
  \frac{A(\varepsilon)}4\le N(\varepsilon,\delta)\le\lceil2A(\varepsilon)\rceil+1.
  $$
  The new auxiliary quantity $A$ depends on the fixed regret, noise and public locus and is defined in Section 3.

The agenda's $r_M(\delta)$ is the radius of its identified set around $M$. It is not itself the minimax error floor $F$ introduced in Section 2. When $L\delta<1$ in the stipulated small-regret regime, $F$ is half the largest compatible-pair distance restricted to $K$. At general regret the mixed-graph formula is needed. The agenda's binary entropy $H(\zeta)$ is measured in bits; the proof uses natural logarithms, so $C_{\mathrm{cap}}(\zeta)=(\ln 2)(1-H(\zeta))$.

## 1. The recovery problem and main results

If two admissible causal models share a complete legal response table, their reads have identical laws under every adaptive policy. Two distinct compatible roots then already force a positive error floor. How many additional observations are required to distinguish the physical reports when a target lies just above that floor?

Fix a known admissible utility with the original nonvanishing signed and sensitive action-gap margin, true parameters in the two binary DAG family, and a public compact locus $K$. Let $d(\theta,y)$ equal one for different graphs, and otherwise the maximum difference of all three parameter entries. A report is one graph and a physical parameter triple in $\{G_\to,G_\leftarrow\}\times[0,1]^3$; randomization is allowed. As in A2, the estimate need not belong to $K$ or satisfy the true-model margin and edge-strength constraints. Let $D_{\rm diam}$ be the physical diameter of $K$. For each rational mixture $q$ of all 16 intervention profiles, let $s_\theta(q)$ be the native expected utility gap.

For positive $\delta$, define the clean legal response interval $I_\theta(q)=[\ell_\theta(q),u_\theta(q)]$, where $\ell=\max(0,1-\delta/s)$ for positive $s$ and zero otherwise, and $u=1$ for nonnegative $s$ and $\min(1,\delta/(-s))$ for negative $s$. At $\delta=0$, a nonzero score forces the correct action; a tie permits any $p$. The observed interval is $J=\zeta+(1-2\zeta)I$, with $\zeta\in[0,1/2)$. Nature commits to $\theta$ and one value at every rational query before the private seed. Repeated samples are conditionally independent Bernoulli draws at that value. Let $R_N$ be the infimum worst expected physical loss at cap $N$, and $N^*(\varepsilon)$ the least cap admitting a strategy of risk at most $\varepsilon$. The bound is on the deterministic read cap, not the expected number of reads.

**Main results.**

- Let $F$ be the supremum radius of a set of truths sharing one complete legal table. A target $\varepsilon<F$ is impossible; $\varepsilon>F$ is feasible with a finite cap. At $\varepsilon=F$, attainment is determined by the variational price $A$ below.
- For every noise and regret, at a finitely attainable target,
  $$\frac{A(\varepsilon)}4\le N^*(\varepsilon)\le\lceil 2A(\varepsilon)\rceil+1.$$
  A finite-cap strategy exists if and only if some finite length is feasible. Zero reads suffice if and only if $R(K)\le\varepsilon$; for a positive cap, $N^*\asymp 1+A$ with absolute constants. The price $A$ is defined through public physical Bayes geometry, local likelihood splits and path variation, rather than by optimizing over strategies.
- At zero regret and whenever $\varepsilon\ge C_K\delta$, for $0<\varepsilon\le D_{\rm diam}/32$,
  $$N^*\asymp_K\frac{\ln(P(K,8\varepsilon)+1)}{C_{\mathrm{cap}}(\zeta)}+
  \frac{\ln(D_{\rm diam}/\varepsilon)}{C_{\mathrm{test}}(\zeta)},$$
  where $P(K,r)$ is the maximal $r$-packing, $C_{\mathrm{cap}}=(\ln 2)(1-H(\zeta))$, and $C_{\mathrm{test}}=-\ln(2\sqrt{\zeta(1-\zeta)})$, infinite at zero noise, so the second term vanishes there.
- The proposed sharp leading Shannon-capacity multiplier is false in an admissible scalar native sublocus.
- The finite public risk sandwich below determines the positive-regret finite-read risk curve to arbitrary precision when finite public nets are available. Together with $A$, it provides matching bounds at the exact target throughout the crossover, including arbitrarily close to $F$.

A separately kernel-checked exact-target refinement gives a finite certified LP search for positive regret and small positive-noise targets, with no more than six times the unrestricted optimal cap, when the optimal cap is finite (including a tight risk constraint), provided finite public nets and certified LP evaluation are available.
The empirical 16–16,384-read project is separate from the theoretical cap. In the inner positive-regret band $F(\delta)<\varepsilon<C_K\delta$, the matching price is variational; a general closed-form evaluation in $x=\varepsilon-F(\delta)$ across continuum loci is not provided. Efficient computation for arbitrary abstract compact sets is not claimed.

## 2. Exact ambiguity floor and physical cone

For a truth set $S$, legal intervals have a common complete table if and only if they intersect at every rational query $q$. Pairwise intersection suffices coordinatewise by the interval Helly property. This follows the pairwise regret-overlap viewpoint of [6]; the coordinatewise interval argument and mixed-graph physical radius are derived here. Write $S_p$ for the truths for which one entire clean table $p$ is legal. The graph-conditioned radii $r_g(S_p)$ are half the suprema of the within-graph MAX distances (zero for an empty group). 

**Lemma 2.1 (physical report cone).** For a randomized report with graph mass $w_g$, conditional mean $y_g$, and loss cap $t_i$ on truth $i$ in graph $g$, the exact feasibility inequalities are

$$
t_i+t_j\ge 2-(2-d_{ij})w_g
$$

for all same-graph pairs, including $i=j$, with $w_0+w_1=1$. Jensen's inequality permits replacing conditional distributions by conditional means. In scaled coordinates, intersect intervals of radii $t_i-1+w_g$ around $w_g\theta_i$; pairwise MAX inequalities ensure intersection. The scaled physical cube can be imposed without loss since the interval centers lie in it.

**Lemma 2.2 (exact fiber radius).** If only one graph occurs, the radius is half the MAX diameter of that fiber; if both occur, it is

$$
R(S_p)=1-\frac{(1-r_0(S_p))(1-r_1(S_p))}{2-r_0(S_p)-r_1(S_p)}.
$$

Take the graph-conditioned centers and the balancing graph mass to achieve it by one no-read randomized physical report. For the converse, a same-graph pair gives half its MAX distance; for two pairs from distinct graphs, the physical pair inequalities, balanced with the complementary radii, give the displayed mixed radius. These inequalities hold for every actual adaptive tree under the shared table; integrate over arbitrary private randomization. Supremizing the pairs in each graph gives the exact obstruction, without an attainment assumption. Set $F=\sup_p R(S_p)$ (an empty fiber has radius zero). Every policy with risk at most $\varepsilon$ therefore requires $\varepsilon\ge F$.

**Lemma 2.3 (finite sampled-action recovery above the floor).** If $K$ is a compact admissible locus and $\varepsilon>F$, a single finite deterministic-cap policy exists, for every $0\le\zeta<1/2$ and every $\delta\ge0$. Equality is decided by the exact acquisition price in Section 3.

Proof: encode an actual world as its graph and physical coordinates together with its complete clean table in the compact product cube $[0,1]^Q$. Legal worlds form a compact set: each regret inequality is closed and depends continuously on the model and the one table coordinate. This works even at $\delta=0$, because the regret constraint itself is continuous, despite the endpoint formulas at ties.

For every table $p$ in the cube choose a no-read report law $\mu_p$ with risk at most $F$ on its exact fiber, as given by Lemma 2.2. Fix $\xi=(\varepsilon-F)/2>0$. The legal worlds on which this law has risk at least $F+\xi$ form a compact set, disjoint from the exact fiber. Each such world differs from $p$ at some observed coordinate, since the corruption map is injective for $\zeta<1/2$. A finite subcover of strict coordinate-separation neighborhoods produces a finite rational panel $Q_p$ and a positive radius $e_p$ such that whenever all those observed means are within $e_p$ of the table's observed means, the report law has risk less than $F+\xi$.

The neighborhoods of each $p$ in the entire table cube with coordinate radius $e_p/3$ give another open cover. Select finitely many by compactness, take their panel union $Q_{\rm pan}$, and take the minimum of their positive radii divided by three. From empirical means within this common tolerance, a single public selector chooses any retained table with empirical coordinates within $2e_p/3$ of its center. Some retained table qualifies, and any qualifying table is safe on the true world. The selector takes only observed estimates and outputs a single physical report drawn according to its chosen law.

Repeat each panel query independently $k$ times. The centered Bernoulli sum has zero cross moments and second moment at most $k$, so Chebyshev and a union bound give failure probability at most $|Q_{\rm pan}|/(k e^2)$, with the common tolerance $e>0$. Choose a finite $k$ making this at most $\xi$. If no empirical center qualifies, use any physical report of loss at most one. On the bad estimation event we bound the loss of whichever report is selected by one. The expected loss is at most $F+2\xi=\varepsilon$. The deterministic cap is $k|Q_{\rm pan}|$. The randomized terminal selector is a genuine policy: for every finite prior, minimize the weighted terminal loss at each history, then apply the exact finite-prior separation and compact policy-law construction of Section 3. This avoids assigning a distinct observer policy to an unknown world.

Under the stipulated uniform O34 local-radius premise, every compatible pair has physical distance at most $L\delta$ for sufficiently small positive $\delta$. If $L\delta<1$, no compatible fiber spans both graphs; $F$ is half the largest compatible-pair distance restricted to $K$, and $F\le L\delta/2$. At zero regret each shared table is compatible at every positive regret, so the same bound gives $F=0$. These are floor statements, not sharp finite-sample rates on their own.

## 3. A local acquisition price and matching bounds

A useful distinction is between uncertainty about the truth and uncertainty that matters for the final report. A query need not identify the entire causal model. If two possible models share a graph and their acceptable risk regions intersect, the same parameter report can serve both. Conversely, when several regions jointly fail to intersect, testing each pair separately can overcharge evidence which one query provides to several pairs. The physical Bayes risk below retains the joint loss; the query operator accounts for the evidence once, before selecting a report.

**Definition 3.1 (public acquisition price).** Enumerate the full rational query menu $Q$. Choose a function $c:Q\to(0,\infty)$ with finite sublevel sets; add an idle label of price zero. For each finite set $W$ of actual worlds (truth and persistent complete legal table), add one auxiliary fair-bit world of zero physical terminal loss. It is a proof device, not a physical source of evidence.

Write $z$ for a nonnegative weight vector indexed by the augmented set, $z_*$ for its auxiliary weight, and $B(z)$ for the minimum weighted physical terminal loss. The target plane is $E(z)=\varepsilon\sum_{w\in W}z_w+z_*$. Write $\bar p_w(q)=\zeta+(1-2\zeta)p_w(q)$ for each actual world’s observed mean, and $\bar p_*=1/2$ for the auxiliary world. The two unnormalized successor weights at label $q$ are $z^0=z\odot(1-\bar p(q))$ and $z^1=z\odot\bar p(q)$. Put $P_q H(z)=H(z^0)+H(z^1)$ and $D_qH=H-P_qH-c(q)z_*$. For idle, both successors are $z/2$.

A controlled path consists of surfaces $H_t$ for $0\le t\le T$, velocities $v_t$, a scalar $\alpha_t$, and nonnegative nondecreasing controls $V_\alpha(t),V_v(t)$. The conditions are:

1. $H_0=B$, $H_T\le E$, and $H_t(z/2)=H_t(z)/2$.
2. On a dense, full-measure set of regular times, $v_t(z)\ge0$, $0\le\alpha_t\le1$. For every fixed $z$, $v_t(z)$ is integrable and $H_s(z)-H_t(z)=\int_s^t v_r(z)\,dr$. Continuity of $H_t$ in time is uniform over the pair of split weights for all labels at fixed $z$.
3. For regular $s\le t$, $|\alpha_t-\alpha_s|\le V_\alpha(t)-V_\alpha(s)$, and the truncated log distance between $v_t(z)$ and $v_s(z)$ is at most $V_v(t)-V_v(s)$ for every nonnegative $z$. Here $\ell(u,v)=\min(1,|\ln u-\ln v|)$ if both are positive, zero if both vanish, and one if exactly one vanishes.
4. At every regular time and weight vector, the local inequality is
   $$
   \sup_{q\in Q\cup\{\mathrm{idle}\}}\{D_qH_t(z)-(1-\alpha_t)P_qv_t(z)\}\ge\alpha_t v_t(z).
   $$

The length is $L=T+V_\alpha(T)+V_v(T)$. Piecewise continuously differentiable paths with finite variation measured in the supremum-over-weights truncated-log metric $d_{\rm vel}(v,w)=\sup_{z\ge0}\ell(v(z),w(z))$ (and ordinary variation for $\alpha$) furnish common controls by cumulative variation; the formulation also permits jumps at regularity breakpoints.

Call $L$ feasible if there is one common coercive $c$ so that **every finite set of actual worlds** has a controlled path of length at most $L$. Let $A(\varepsilon)$ be the infimum of feasible lengths, or $+\infty$ when none exist. The definition involves public legal worlds and local likelihood splits, not an infimum over adaptive policies.

The recursive structure is a finite-horizon Bellman recursion. The joint path comparison uses finite-dimensional convex separation [21] and tightness and weak compactness of probability measures [18].

**Theorem 3.2 (matching acquisition at the exact target).** A finite cap exists if and only if a finite length is feasible. When finite,
$$
\frac{A(\varepsilon)}4\le N^*(\varepsilon)\le \lceil 2A(\varepsilon)\rceil+1.
$$
For any feasible length $L$, the upper cap is $\lceil2L\rceil$. The statements hold for the original rational menu, both graphs, every persistent legal table, all $0\le\zeta<1/2$, and private randomization. No excess in the target risk is introduced. The price is extended-real in the displayed definition; Lean’s real infimum is guarded by finite feasibility. The all-world policy is an existence result obtained by compactness, not an efficient algorithm for arbitrary compact input.

*Proof strategy.* The converse turns any real adaptive policy into one common gauge and a path on each finite prior problem. The constructive proof compiles short arcs into ordinary queries, then uses separation and tightness to combine the finite-prior results into a single policy. This last step is necessary: a decoder chosen for the unknown true world would not be an admissible policy.

**Lemma 3.3 (interpolation from an adaptive policy).** Suppose $N$ reads meet the target. View the private seed as a probability distribution over complete binary trees of depth $N$, padding stopped branches with idle fair bits. Under auxiliary independent fair bits this induces a finite occupation measure on the countable query menu. Assign nondecreasing prices by enumerating labels and choosing tail cutoffs so that the sum of priced occupation tails is summable and at most one. This gives one positive coercive gauge with expected auxiliary cost at most one, independent of the finite world set.

For each finite set let $U_k(z)$ be the infimum of weighted actual risk plus auxiliary query cost at horizon $k$. Padding gives $U_{k+1}\le U_k$, and the finite tree recurrence gives the split formula, taking infima. Also $U_0=B$, $U_N\le E$. On a unit interval $k<t<k+1$, interpolate $H_t=(1-s)U_k+s U_{k+1}$, $s=t-k$; set $v=U_k-U_{k+1}$, $\alpha=1-s$. Choose one arbitrarily near-minimizing first query for $U_{k+1}(z)$. Then $D_qU_k\ge v(z)-e$ and $D_qU_{k+1}\ge P_qv(z)-e$ for the same label. Interpolation proves the required local inequality with arbitrarily small $e>0$. The clocks $V_\alpha(t)=t+\lfloor t\rfloor$, $V_v(t)=\lfloor t\rfloor$ satisfy the controls and give length $4N$. Half scaling follows from homogeneity. Since the Bayes envelopes lie between zero and total prior weight, the interpolation is uniformly continuous on all splits of a fixed prior. This proves the converse.

**Lemma 3.4 (one query for a short arc).** Let $h=t_1-t_0$, and let $\Delta_\alpha,\Delta_v$ be oscillations of the controls in the open interval. Suppose $h+\Delta_\alpha+\Delta_v\le1/2$. At any regular time $s$ in the arc, for every nonnegative weight vector,
$$
V(z):=H_{t_0}(z)-H_{t_1}(z)\le h e^{\Delta_v}v_s(z)\le(1-\Delta_\alpha)v_s(z)/2.
$$
The first inequality integrates the truncated-log ratio bound (zero velocities have matching support when the metric is less than one). The second uses $(1-\Delta_v)e^{\Delta_v}\le1$ and $h+\Delta_\alpha+\Delta_v\le1/2$.

At a regular time close to the left endpoint, if $\alpha_s\ge(1-\Delta_\alpha)/2$, the local inequality gives $D_qH_{t_0}\ge V$ up to arbitrarily small endpoint and near-maximizer errors. Otherwise choose a regular time near the right endpoint: $1-\alpha_s\ge(1-\Delta_\alpha)/2$, because the scalar oscillation is at most $\Delta_\alpha$. The local inequality gives $D_qH_{t_1}\ge P_qV$ up to the same errors; hence $D_qH_{t_0}=D_qH_{t_1}+V-P_qV\ge V$. Uniform continuity on split weights permits selecting these times before selecting the label. In either case,
$$
\inf_q\{c(q)z_*+P_qH_{t_0}(z)\}\le H_{t_1}(z).
$$
This compiles the interval into one ordinary query.

**Lemma 3.5 (partition and finite-prior compiler).** The cumulative clock $C(t)=t+V_\alpha(t)+V_v(t)$ is monotone. Use cuts $t_j=\sup(\{t\in[0,T]:C(t)\le j/2\}\cup\{0\})$, for $j=0,\ldots,\lceil2L\rceil$. Cuts begin at zero and end at $T$. In a nonempty open bin the clock lies between consecutive half-integers. Thus the sum of elapsed time and both control oscillations is at most $1/2$, even if the clock jumps at a cut. Apply Lemma 3.4; a repeated cut uses idle. By backward composition, for every augmented prior there is a legal cap-$\lceil2L\rceil$ finite-world tree with weighted risk and auxiliary price arbitrarily close to or below the target plane. Query choices use only the observed prefix.

**Lemma 3.6 (one policy for all worlds).** In each finite set the risk vector and auxiliary cost of trees lie in finite-dimensional space. If no convex mixture approximated the componentwise target, strict separation by a nonnegative prior vector would contradict Lemma 3.5. Convert finite mixtures to probability measures on depth-capped trees. Under auxiliary fair bits every node of depth $j$ is reached with weight $2^{-j}$. The expected gauge cost bounds the probability that its label has price over $R$ by $2^{j+1}/R$ for approximate mixtures. Coercivity and the finitely many nodes give tightness, and physical reports lie in the compact two-graph report cube. Each actual world's physical risk is bounded and continuous on the tree space (labels have discrete topology). Gauge cost is lower semicontinuous, so a tight subsequence limit preserves all risks and the price bound. The resulting compact price-bounded space of policy laws has the finite-intersection property for all actual legal worlds. Intersecting yields one law on trees meeting the risk bound at exactly $\varepsilon$ and a deterministic read cap. Idle steps use private randomness and need not be physically read. This proves the upper bound for each feasible $L$. For the infimum, choose $L<A+1/4$; the same proof with $\lceil2A\rceil+1$ bins gives the stated cap. $\square$

The price matches the unrestricted adaptive budget up to absolute multiplicative and additive constants, including in the positive-regret crossover. In the inner band $F(\delta)<\varepsilon<C_K\delta$, this is a variational characterization, not a uniform closed-form evaluation of the dependence on $x=\varepsilon-F(\delta)$ across arbitrary continuum loci. A zero-read report is tested separately.

### Example 3.7. The floor alone does not determine acquisition cost

The following elementary illustration uses the scalar native family from Section 6; it is not an additional Lean declaration. Fix $\delta=1/1000$, $\zeta=1/5$ and the utility, graph, child probabilities, margin and ambient O34 constants of that section. In root coordinate $a$, let
$$
I_-=[399/1000,401/1000],\quad I_+=[599/1000,601/1000].
$$
Compare the compact loci $K_-=I_-$ and $K_{\pm}=I_-\cup I_+$, with the other coordinates fixed. Every two roots in the same interval are compatible over the full menu: the score difference of each pure profile is at most twice the root difference, hence at most $4\delta$, and the same is true for mixtures. For opposite signed scores $u,-v$ with $u,v>0$, $uv/(u+v)\le(u+v)/4\le\delta$ guarantees legal-interval overlap. Coordinatewise interval intersection then gives a common persistent table for each interval.

Cross-interval pairs are incompatible at the rational mixture with weights $4/7$ on (idle X, set Y=0) and $3/7$ on (set X=1, set Y=1). Its score is $(2a-1)/7$, of absolute value at least $99/3500$ on both intervals. After regret and corruption, the observed mean is at most $73/330<1/2$ on $I_-$ and at least $257/330>1/2$ on $I_+$. Both loci therefore have the same exact floor $F=1/1000$ by Lemma 2.2.

On $K_-$ the interval midpoint achieves the floor without any reads. On $K_{\pm}$ repeated reads of the displayed mixture followed by a majority vote and the corresponding interval midpoint have a uniform error probability exponentially small in $N$ (Hoeffding's inequality [20]). Their expected physical loss is at most $F$ plus that probability; hence $N(F+x,\delta)=O(\ln(1/x))$.

For the converse on $K_{\pm}$, fix one shared legal table for each interval and give its two endpoints equal weight. The endpoint-average loss of any report is at least $F$; if its reported root is on the wrong side of $1/2$ (or its graph is wrong), that average is at least $1/10$, so its excess is at least $99/1000$. Classify an arbitrary report by the side of its root (assign wrong-graph reports arbitrarily). At every fixed private seed each depth-$N$ padded history has likelihood at least $\zeta^N$ under either table. The sum of the minima of their likelihoods is at least $(2\zeta)^N$, and equal-prior classification error is at least half this quantity. The bound survives averaging the private seed. Thus every admissible adaptive policy satisfies
$$
x\ge\frac{99}{2000}(2\zeta)^N.
$$
For $x\downarrow0$, this gives $N(F+x,\delta)=\Theta(\ln(1/x))$ on $K_{\pm}$, in contrast to zero reads on $K_-$. These are continuous compact loci with identical regret, corruption, utility, margin, ambient O34 bound and positive floor. The comparison demonstrates why these scalar parameters and the floor cannot alone specify a common sharp order for acquisition. It does not evaluate the inner-band law for all continuum geometries.

## 4. Finite public evaluation of the full positive-regret risk

Seinari [8], §12.3, already gives a local finite-matrix criterion for logarithmic recovery, including the transition window, and a whole-target finite approximation at the same read budget. Here we give explicit transfer bounds in the original mixed-graph physical loss, eliminate discretization of reports in the sequence-form LP on the finite legal bank, and use strict improvement under the hypotheses of Theorem 4.2 to certify the exact target. The all-world path comparison of Section 3 is separate. We do not claim the first finite approximation of the problem.

At positive regret $\delta$, the full original rational query menu admits a finite rational $L^1$ mesh of radius $h>0$. The native model scores are $4$-Lipschitz in same-graph MAX parameter distance (the fixed known action gaps lie in $[-1,1]$) and $1$-Lipschitz in the query weights. The clean legal interval endpoints are $1/\delta$-Lipschitz in the score. Fix a same-graph truth net of radius $\eta>0$ made of actual admissible points of $K$. Such finite nets exist by total boundedness of the physical and query cubes, choosing representatives from the actual sets.

At every grid truth and grid query, project the fractions $i/k$, $0\le i\le k$, onto the clean legal interval. This is a legal $1/k$-net of that interval. Form the finite Cartesian product of these possible response rows, separately for every grid truth. Complete each row to the entire rational menu by selecting a nearest mesh query $j(q)$ (identity on the mesh) and projecting the clean row value there onto the actual interval at $q$. Apply the original corruption map to these clean responses. Thus every grid world is an actual persistent legal world, not an experiment with resampled row values.

Put $L_q=(1-2\zeta)/\delta$ and $L_\theta=4(1-2\zeta)/\delta$. Write $R_N$ for the infimal full worst expected physical risk, and $R_N^{\rm grid}$ for the infimum over privately randomized policies querying only the mesh, on the finite bank of completed worlds. Then

$$
R_N^{\rm grid}-N L_q h\le R_N\le R_N^{\rm grid}+\eta+N\left(L_\theta\eta+\frac{1-2\zeta}{k}\right).
$$

Proof: for the left inequality, relabel each node of an arbitrary original randomized adaptive tree by its nearest mesh query, preserving the original tree structure and observed branches. The complete table on a grid world differs between a nominal query and its mesh label by at most $L_q h$. The risk-transfer induction gives error at most $NL_q h$ per world; push forward the actual private probability law on trees.

For the right inequality, an arbitrary actual world has a nearby same-graph grid truth. Project its clean means at all mesh labels onto the legal intervals at that truth, then approximate by the projected fraction values, selecting one fixed completed row. The observed mean discrepancy is at most $L_\theta\eta+(1-2\zeta)/k$ simultaneously on the mesh, and the physical loss discrepancy at any report is at most $\eta$. The same actual-tree risk-transfer induction applies to every policy supported on mesh labels, then integrates over its randomization. This gives the right inequality. No hidden world is used by the observer.

### A fixed finite LP with arbitrary accuracy

For a specified cap $N$ and additive accuracy $s>0$, choose the three mesh spacings so that the grid transfer error in each direction is at most $s/2$. Separately choose a finite same-graph physical report net of radius $s/4$. All complete depth-$N$ trees using the finite query mesh and finite report net form a finite column set. Each column's risk vector uses actual branch likelihoods from the complete persistent rows and the original graph/MAX loss. The LP minimizes the worst row risk over nonnegative weights on those columns with sum one.

Every feasible LP represents a genuine native randomized policy. Conversely, start with a mesh-query policy law on the continuous report cube. Round the terminal reports within graph, changing risk by at most $s/4$ for every row. Finite-prior separation, using a further $s/4$ slack, supplies a mixture on the finite column set at the increased target. Consequently this one public finite LP brackets the full deterministic-cap feasibility curve to additive $s$ in both directions, with the cap unchanged. This argument does not require enumerating all arbitrary rational policies or replacing the original loss. The finite column set can be enormous; no efficient computational complexity is claimed. The alternative exact sequence-form program below avoids enumerating columns.

### Exact compact-report sequence-form program

Realization weights follow the sequence-form representation of extensive games with perfect recall [19]. The terminal physical cone and the persistent-table risk constraints below specialize it to the O35 problem.
For a finite truth net and finite legal row bank $W$, let $Q_h$ be the finite query menu and let $\tau$ denote a history of query/bit pairs of length at most $N$. Use a nonnegative realization weight $a_\tau$, with $a_{\emptyset}=1$. At nonterminal histories choose $a_{\tau,q}\ge0$ subject to $\sum_q a_{\tau,q}=a_\tau$ and $a_{\tau(q,0)}=a_{\tau(q,1)}=a_{\tau,q}$. At leaves use nonnegative scaled graph masses $w_{\tau,g}\ge0$ with $w_{\tau,0}+w_{\tau,1}=a_\tau$ and scaled loss variables $t_{\tau,i}$. The joint physical cone is

$$
t_{\tau,i}+t_{\tau,j}\ge 2a_\tau-(2-d_{ij})w_{\tau,g}
$$

for every same-graph pair, including diagonals. For each persistent row $w=(\theta_i,p)$, form its actual likelihood $L_w(\tau)=\prod_{(q,b)\in \tau}\bar p_w(q)^b(1-\bar p_w(q))^{1-b}$. Here $\bar p_w(q)$ is the observed probability after corruption, and the product respects the history order. Minimize $R$ subject to

$$
\sum_{|\tau|=N} L_w(\tau)t_{\tau,i}\le R
$$

for every row $w$. All coefficients are public; no hidden world chooses a branch. This finite linear program has value $R_N^{\rm grid}$. At a reached positive-mass history the analyst chooses query $q$ with probability $a_{\tau,q}/a_\tau$. At a leaf, normalize the physical cone by $a_\tau$ and take one report lottery by coordinate interval intersection.

Induction gives history probability $a_\tau L_w(\tau)$. Each LP risk row bounds the actual policy risk from above; individual caps may be slack. Any randomized complete-history policy induces these realization weights before bit likelihood, and its conditional report laws give feasible scaled physical-cone variables. The LP therefore optimizes all adaptive randomized strategies on the finite bank. No efficient bound on the size of the LP is asserted. This is a concrete evaluation procedure for the discretization theorem; the unrestricted infinite-menu exact-target proof is separate.

**Exact recursive formulation.** An equivalent finite LP introduces at every history node its remaining mass $a$ and row risk bounds $r_i\in[0,a]$. At terminal nodes the two graph masses sum to $a$ and the displayed pair inequalities apply. At an internal node with remaining depth $n+1$, the two child nodes for a query $q$ both have mass $b_q\ge0$, and $\sum_q b_q=a$. If their row risks are $v_{q,0,i}$ and $v_{q,1,i}$, impose
$$
\sum_q [(1-\bar p_i(q))v_{q,0,i}+\bar p_i(q)v_{q,1,i}]\le r_i.
$$
The root mass is one and each root row risk is at most the desired target. Expanding this recursion gives exactly the original history LP, with bounded auxiliary risk variables. Every constraint is linear in the optimization variables.

The kernel proof first realizes the *unnormalized* physical leaf cone as two physical reports with graph masses $w_b$, including cases with zero weight or an absent graph. Induction shows that the sequence-form risk set is compact (a projection of a closed subset of a finite product of unit boxes) and convex (mix parallel realization masses and row bounds). Each native pure depth-capped tree embeds in this set. Every private probability law then embeds by integration into the closed convex set, so there is no loss in the LP comparison. Conversely, for each nonnegative prior, weighted selection of a query, and at a leaf of a graph report, gives a native pure tree with weighted risk no greater than the sequence bound. Finite-prior separation and compactness on the finite-label tree space produce one native private law with all row risks at or below the LP bounds. This proof also covers equality at the target, and does not need report discretization. The direct normalized history policy described above supplies the elementary behavioral realization.

The exact equivalence is `native_sequence_exact`. The full positive-regret finite-world transfer at any prescribed accuracy is `native_finite_sequence_accuracy`; substituting this LP into the exact-target sixfold compiler gives `native_exact_target_sequence_family`. Thus the auxiliary computational result avoids enumerating pure-policy columns or rounding terminal physical coordinates. It still requires finite public query/truth/table nets and certified arithmetic, and does not promise an efficient complexity bound for arbitrary compact input.

### Sixfold exact-target compilation in the positive-noise inner regime

**Theorem 4.2 (exact-target certified finite search).** Suppose $\delta>0$, $0<\zeta<1/2$, and the public locus contains two admissible models at physical distance at least $D>0$. Assume $0<\varepsilon\le D/32$, and that finite public nets and certified finite LP evaluation are available. There is a single public dyadic family of finite LP tests: a successful test at cap $3n$, $n=2^k$, certifies one actual native policy of risk at most $\varepsilon$; if any original policy is feasible at a positive cap $N$, the first successful dyadic test has cap at most $6N$. In particular, the exact target is attained within $6N^*(\varepsilon)$, including equality at the unrestricted optimal cap. The existence and correctness of the public test family, and the strict improvement used below, are kernel checked.

Put $p_n=(\zeta/(1-\zeta))^n>0$. The uniform strict improvement is

$$
\mathrm{Feas}(n,\varepsilon)\ \Longrightarrow\ \mathrm{Feas}(3n,\varepsilon-Dp_n/128).
$$

Proof: approximate the given native law at the same cap by a finite private mixture, with uniformly increased risk at most $\varepsilon'=\varepsilon+Dp_n/512\le D/16$. This approximation follows from the finite-grid and finite-report transfers of Section 4, with the same actual law on every legal world. Execute three independent copies, all on the same persistent complete table. If the first two reports have physical distance at least $D/4$, return the third; otherwise choose one of the first pair by an independent private fair bit. This is a publicly defined native tree mixture of deterministic depth $3n$, not an oracle selection.

For every actual world $w$, one of the two witness models has distance at least $D/2$ from its truth. Select an actual optimal legal table there for the proof alone, yielding a comparison world $w'$. Markov's inequality places the first report within $D/8$ of its own truth with probability at least $1/2$ and places a report under $w'$ within $D/8$ of that remote truth with probability at least $1/2$. For any nonnegative terminal statistic, its expectation under $w$ dominates $p_n$ times its expectation under $w'$: every adaptive transcript likelihood factor has ratio at least $\zeta/(1-\zeta)$, for each fixed private tree, and the same inequality survives private mixing. Thus under $w$ the second report is within $D/8$ of the remote truth with probability at least $p_n/2$. Conditional independence of the two copies on the one fixed table gives their separation event probability at least $p_n/4$ by the physical triangle inequality. On that event the average loss of the first pair is at least $D/8$, and the independent third report has expected loss at most $\varepsilon'\le D/16$. The signed improvement in expected MAX loss is at least $Dp_n/64$. Subtract the approximation slack $Dp_n/512$ to obtain the stated conservative margin $Dp_n/128$. No clipping to an unobservable fiber or resampling of the complete table is used.

At dyadic $n$ set $s_n=Dp_n/512$. Select the public finite LP of Section 4 at cap $3n$ and additive precision $s_n$. Test feasibility at target $\varepsilon-s_n$. Success certifies the original exact target $\varepsilon$ by the uniform transfer. If the original cap $n$ is feasible at target $\varepsilon$, strict improvement gives feasibility at cap $3n$ with target at most $\varepsilon-4s_n$; the finite LP approximation then guarantees feasibility at $\varepsilon-3s_n$, with positive margin for a certified numerical tolerance. Padding with idle identical-branch steps preserves risk. The first dyadic cap $n\ge N^*(\varepsilon)>0$ satisfies $n\le2N^*(\varepsilon)$, so the tested cap is at most $6N^*(\varepsilon)$. A search over the positive dyadic caps therefore terminates by that bound whenever the optimum is finite. Zero reads are decided separately by the exact physical radius. Computation can be enormous; the general all-noise path theorem remains the result for larger targets and zero noise. This refinement does not assert an elementary near-floor exponent.

The checked declarations are:

- `native_finite_support_approx`, `native_noise_report_transfer`;
- `finiteReportStat_separation`, `finiteReportStat_pair_gain`;
- `finiteReportStat_triple_realization`, `native_strict_target_improvement`;
- `native_exact_target_finite_test`;
- `native_exact_target_sixfold_family`.

The latter formalizes the single public family with sound success and a sixfold guaranteed successful cap; practical generation of finite nets is conditional on the public locus being given in a computationally effective form.


## 5. Explicit zero-regret and outer positive-regret rate

Let $s_\theta\in[-1,1]^{16}$ be the pure-profile score vector. There is a forward Lipschitz constant $C_f$ on each graph, and a global inverse Lipschitz constant $C_{\rm inv}$ on $K$ from the official uniform O34 premise (a score span of $\eta$ implies shared regret at most $\eta/4$, and thus physical distance at most $L\eta/4$ in the local regime; larger spans use the bounded physical diameter). Fix $h=c_K\varepsilon$, sufficiently small, and impose $\delta\le c h$ for a sufficiently small utility-dependent constant $c$. Write $\alpha_{\rm anch}=\lambda/(1+\lambda)$.

**Public occupied-cell geometry.** For each of the sixteen scores, use the public score image of $K$. A maximal $h$-separated finite subset of any bounded part of that image is an $h$-cover of the part. It consists of actual score values and can be sorted. Its number is at most the physical packing number at spacing $h/C_f$ (if the corresponding truths have different graphs their distance is one, and for small $h$ this is also sufficient). At each consecutive pair of these centers use their midpoint as cut; consecutive midpoints are separated by at least $h$, so all distinct cuts are $h$-separated. If the number is not a power of two, use the truncated rank tree, padding levels with idle identical-branch transitions, rather than adding repeated cuts. For the two graph chambers, packing numbers at fixed multiples of $\varepsilon$ are comparable up to fixed constants: inside any physical ball of radius $\varepsilon$ a same-graph subpacking at spacing $c'\varepsilon$ has at most $(1+4/c')^3$ points by subdivision into coordinate cubes, and the two graph labels add at most two such chambers.

When $0<\zeta<1/2$, put $w_{\rm cell}=h/\zeta$. If $w_{\rm cell}\ge2$, use the whole score range as the fine region and omit coarse search. Otherwise use three lattices of coarse cells, of spacing $w_{\rm cell}$ and shifts $0,w_{\rm cell}/3,2w_{\rm cell}/3$; each cell is left-closed and right-open. List only occupied cells in order. Each interior cut is the left boundary of the next occupied cell, lying in $[-1,1]$. A cut from one lattice is at distance at least $w_{\rm cell}/3$ from any cut of the other lattices. Put $\gamma=w_{\rm cell}/6$. Consequently at most one of the three grids can have an interior cut at distance strictly less than $\gamma$ from the true score; the other two have valid $\gamma$-margin comparisons on the whole menu of their ordered cell queries. Occupied-cell cardinality is at most twice the physical packing number at spacing $w_{\rm cell}/C_f$: separate ranked cells into alternating ranks, choose one actual score in each, and observe that each pair has at least one full cell between them. With $w_{\rm cell}\ge h$, this is at most a fixed multiple of $P(K,\varepsilon)$. For each occupied cell construct an $h$-separated cover of the score values within that cell as above. Its centers lie within the same cell as every truth assigned to it, hence the distance between the truth and any center is bounded by $w_{\rm cell}$. Empty and out-of-range coarse outcomes can use a fixed fallback. All choices are functions of public $K$, utility, tolerance and geometry, not of the hidden world. The Lean proof constructs this finite public cover directly from bounded native score images, including nonclosed half-open occupied cells: maximal separated subsets by finite integer bucket injection, ordered enumerations by finite order isomorphisms, exact shifted lattice separation, and occupied-cell cardinality by parity partition. Actual scalar separated scores lift to physically separated truths through the native forward Lipschitz estimate; a largest native packing is attained and covers, and the explicit physical packing-scale comparison is verified by quantization inside the two three-coordinate chambers.

**Native coarse comparison and acquisition.** The weighted ordered search is related to [9, 10], but the following bound is derived for the legal O35 comparisons. A rational mixture of a pure profile with a constant opposite-sign anchor approximates an arbitrary real cut uniformly on $K$ with coefficient at least $\alpha_{\rm anch}$. With comparison margin $\gamma$, choose perturbation tolerance $\gamma/2$ in the unscaled score, so its native gap is at least $\alpha_{\rm anch}\gamma/2$. The wrong observed bit has probability at most
$$
r=\zeta+(1-2\zeta)\frac{2\delta}{\alpha_{\rm anch}\gamma}.
$$
The two artificial endpoint cuts are actual constant set-set anchor queries with the appropriate sign, whose error satisfies the same bound since $\gamma\le2$. For $w_{\rm cell}=h/\zeta$, the additive regret fraction is at most $12c\zeta/\alpha_{\rm anch}$; choosing $c\le \alpha_{\rm anch}/48$ gives $r\le\zeta+(1-2\zeta)\zeta/4<1/2$. Thus for $\zeta\to0$ the affinity exponent $C=-\ln(2\sqrt{r(1-r)})$ is comparable to $C_{\rm test}(\zeta)$, while near $1/2$ the gaps $1-2r$ and $1-2\zeta$ are comparable, and the affinity exponents are quadratic in those gaps. The intermediate compact range has comparable positive exponents by continuity. In particular $1+1/C\asymp1/C_{\rm cap}(\zeta)$.

Here is an explicit alternative to noisy backtracking, with the quantitative adaptive algorithm checked in Lean. Maintain positive weights $w_j$ on the ordered occupied cells, initially all equal to one. Select their weighted median $k$, so the total weight on strictly lower cells and on strictly higher cells is each at most half the total. Query both thresholds adjacent to $k$, each with $m$ fresh repeated samples and use majority. For each cell halve its weight for each comparison whose answer disagrees with the sign that cell predicts. At the end output a cell of maximum weight. For a true cell $i$, define
$$
J=\frac{\sum_{j\ne i} w_j}{w_i}.
$$
When both comparisons are correct, the true weight remains unchanged and at least half of the wrong mass is separated from the true cell by one of the two cuts (if the true cell is the median all wrong cells are separated). Thus $J'\le(3/4)J$. Regardless of the two answers, true weight is reduced by at most fourfold and all wrong weights are nonincreasing, so $J'\le4J$. The exact count risk calculation bounds each majority-error probability by $\rho_{\rm aff}^m$, where $\rho_{\rm aff}=2\sqrt{r(1-r)}$; this follows by tilting the error count with $\sqrt{(1-r)/r}$. It is valid conditional on any past observed history and the same persistent legal table. Hence for any natural moment power $\ell$,
$$
\mathbb E[J'^\ell\mid\mathrm{history}]
\le \big[(1-2\rho_{\rm aff}^m)(3/4)^\ell+2\rho_{\rm aff}^m4^\ell\big]J^\ell
$$
when $2\rho_{\rm aff}^m\le1$. If $\ell\ge5$ and $2\rho_{\rm aff}^m\le(3/16)^\ell$, the bracket is at most $(7/8)^\ell$. Returning a wrong cell requires $J\ge1$; for $T$ blocks the failure probability is therefore bounded by $[(7/8)^T(M-1)]^\ell$ for $M$ occupied cells.

Take $C=-\ln \rho_{\rm aff}$, $m=\lceil60/C\rceil$, $\ell=\lfloor mC/10\rfloor$ and $T=\lceil8(\ln(M+1)+\ln(1/\beta_{\rm fail})/\ell)\rceil$, with desired uniform coarse failure probability $0<\beta_{\rm fail}\le1$. The explicit checked inequalities give $\ell\ge5$, $2\rho_{\rm aff}^m\le(3/16)^\ell$, and failure probability $\le \beta_{\rm fail}$. The deterministic real read cap is bounded by
$$
2mT\le 2(60/C+1)[8\ln(M+1)+1]+320\ln(1/\beta_{\rm fail})/C.
$$
This solves the ordered coarse-acquisition problem without knowing the true cell, assuming only a margin condition on its original native comparisons. No union-bound logarithm appears. Public padding uses the same worst cap for all grid and coordinate branches.

**Native fine search and physical composition.** Within the observed coarse cell run an ordered truncated balanced rank tree among its public fine centers. Every actual midpoint query uses five fresh reads. For a cut at distance $d$ from the true score, the signed distance charge is at most $2d$ always, and for $d\ge h$ it is bounded by
$$
80\left(\zeta^3 d+(2\delta/\alpha_{\rm anch})^3/d^2\right).
$$
The checked weighted rank-tree inequality bounds its expected absolute score error by the nearest public center error plus the sum of these charges over internal cuts, **each distinct cut once**. It follows by induction, transferring a target center to the endpoint of an erroneously chosen half with the signed displacement cost. It requires no conditioning on the true index to choose a query. In the coarse success cell, put $k_{\rm fine}=\lceil w_{\rm cell}/h\rceil$. Since the midpoints are $h$-separated, there are at most two in any normalized distance bucket (one on each side), and distances are at most $h k_{\rm fine}$. The elementary telescoping sum $\sum_{j\ge1}j^{-2}\le2$ produces the checked fine expected-loss bound
$$
R=5h+160\zeta^3 h k_{\rm fine}^2+320(2\delta/\alpha_{\rm anch})^3/h^2.
$$
The fine tree of depth $n$ with at most $2^n$ occupied centers uses at most $5n$ real reads. With $w_{\rm cell}=h/\zeta$ and $k_{\rm fine}\le1+1/\zeta$, $R=O(h)$ under the outer regret condition. If $w_{\rm cell}\ge2$ or $\zeta=0$, use the entire score range, $k_{\rm fine}=\lceil2/h\rceil$, and omit coarse reads; then the noise term is again $O(h)$ (zero when $\zeta=0$). Clip the reported score to $[-1,1]$. The checked actual adaptive graft of a fine tree after the observed coarse index has expected score error at most $R+2\beta_{\rm fail}$ on any good grid. Run all three grids with fresh samples and output the median of their final score estimates. At least two grids are good for each true score, and the median lies between the estimates of any such pair, so the expected score error is at most $2(R+2\beta_{\rm fail})$. No model-specific grid selection occurs. Taking $\beta_{\rm fail}=h$ (for fixed $K$, $\ln(1/h)\lesssim_K\ln(D_{\rm diam}/\varepsilon)$) and choosing $h$ small enough makes this score error $O(h)$.

Compose sixteen such trees, then choose one physical report by approximate nearest-score projection to $K$. The original O34 inverse estimate gives joint expected physical error at most $C_{\rm inv}(64(R+2\beta_{\rm fail})+\tau)$, where $\tau>0$ is the public projection tolerance. The deterministic cap is at most
$$
48\left[5n+2(60/C+1)(8\ln(M_{\max}+1)+1)+320\ln(1/\beta_{\rm fail})/C\right].
$$
Here $M_{\max}$ bounds the coarse occupied-cell counts for all sixteen scores and all three shifts, and $n$ bounds the fine rank depth. The no-coarse/no-noise version has cap $80n$ and error at most $C_{\rm inv}(32R+\tau)$. With the public packing construction above, $n=O_K(\ln P(K,\varepsilon))$ and $\ln(M_{\max}+1)=O_K(\ln P(K,\varepsilon))$ in the stipulated small-target regime. Thus the upper order matches the original explicit zero-regret and outer-rate requirements. The observer is a single physical-policy compiler with original rational interventions, persistent legal tables, independent flips, expected MAX risk, and a deterministic from-zero cap.

The optimal deterministic clean table at zero regret remains legal at every positive regret. Two direct kernel-checked lower bounds apply to all adaptive randomized policies: for a packing of $M$ actual truths at pairwise distance at least $2r$, with $\varepsilon\le r/2$,
$$
M\le4[1+(1-2\zeta)^2]^N.
$$
For any two truths at distance $D$,
$$
\varepsilon\ge\frac{D}{4}[4\zeta(1-\zeta)]^N.
$$
The first follows from the adaptive second moment of transcript likelihoods and disjoint proximity balls, and the second from adaptive Hellinger affinity and the physical triangle inequality. The testing and convex-duality perspective [16] provides related context; the likelihood-moment and Hellinger inequalities here are derived for the actual adaptive experiment rather than for a fixed query panel. The resulting lower bounds have the matching order $\max(\ln P/C_{\rm cap},\ln(D/\varepsilon)/C_{\rm test})$ at small targets (omitting the reliability term at zero noise). The original constructive matching rate above holds up to constants depending on the original public locus and utility. The public geometry, packing-number comparison, actual coarse-to-fine policy, uniform capacity comparisons and final tolerance specialization are kernel checked as an explicit matching-order native theorem. Details of the exact constants and parameter regime follow.

### Explicit native matching-rate theorem

For precision about the original scope and the constants, let $P(K,r)$ be the largest finite family of actual admissible truths pairwise at physical distance at least $r$. It is finite and attained: an injective map to the graph bit and three integer coordinate buckets bounds its cardinality by $2(\lceil1/r\rceil+1)^3$. A maximum-cardinality packing covers the physical locus with radius strictly less than $r$; otherwise add an uncovered actual truth. For $0<R\le1$, assigning every fine packing point to a coarse packing center at distance $<R$ preserves the graph. An injection into its center index and three local coordinate buckets gives the verified scaling inequality
$$
P(K,r)\le P(K,R)(\lceil2R/r\rceil+1)^3.
$$
The forward score Lipschitz constant is 4, so every finite scalar $h$-packing lifts to a physical $h/4$-packing. The public shifted-grid data exist for each pure score, with fine size at most $P(K,h/4)$ and coarse cell count at most $2P(K,h/4)$. All these constructions are checked directly.

Choose a uniform $\delta_0>0$ on which the O34 pair bound holds for $0<\delta\le\delta_0$. Define $C_{\rm inv}=\max(L/4,1/(4\delta_0))$, $A_0=22000(C_{\rm inv}+1)$, and set $h=\varepsilon/A_0$. A sufficient outer constant is $C_K=48A_0/\alpha_{\rm anch}$. Fix a positive certified separation $D$ of a pair of admissible truths (one can take half the physical diameter for a nontrivial locus). For
$$
0<\varepsilon\le D/16,\qquad 0\le\delta\le \alpha_{\rm anch}\varepsilon/(48A_0),\qquad 0\le\zeta<1/2,
$$
write $P_\varepsilon=P(K,8\varepsilon)$ and
$$
\mathcal R(\varepsilon,\zeta)=
\frac{\ln(P_\varepsilon+1)}{C_{\rm cap}(\zeta)}
+\begin{cases}
0,&\zeta=0,\\
\ln(D/\varepsilon)/C_{\rm test}(\zeta),&0<\zeta<1/2.
\end{cases}
$$
Let $Q=(\lceil64A_0\rceil+1)^3$ and $J=10^6[1+2\ln(Q+1)+\ln(A_0/D)]$. Then the original feasible deterministic cap satisfies
$$
\frac{\mathcal R(\varepsilon,\zeta)}{100}\le N^*(\varepsilon)\le J\mathcal R(\varepsilon,\zeta).
$$
These constants are deliberately generous; no exact leading coefficient is claimed. $J$ depends on the given utility/regularity and physical separation but not on target, regret or flip probability. The explicit mesh construction has $h\le1$: in the no-coarse branch $\zeta\le h/2$ and $k_{\rm fine}=\lceil2/h\rceil$, while in the other branch $w_{\rm cell}=h/\zeta$ and $k_{\rm fine}=\lceil1/\zeta\rceil$. In either case $\zeta k_{\rm fine}\le1+\zeta$, so the checked fine bound is at most $326h$ under the stated regret inequality. The resulting combined physical expected loss is at most $22000(C_{\rm inv}+1)h=\varepsilon$. The exact coarse-budget and affinity comparisons give the displayed read order, with $C_{\rm cap}(\zeta)$ between $(1-2\zeta)^2/4$ and $(1-2\zeta)^2$.

For the lower bound, use the stronger verified packing inequality, at pairwise spacing $2r$ and $\varepsilon\le r/4$:
$$
(9/16)M\le [1+(1-2\zeta)^2]^N.
$$
At $r=4\varepsilon$, $M=P_\varepsilon\ge2$ by the witness separation. Taking logarithms gives $\ln(M+1)\le16N(1-2\zeta)^2\le64N C_{\rm cap}(\zeta)$. For a pair at distance at least $D$, the checked affinity-risk bound gives $\varepsilon\ge D[4\zeta(1-\zeta)]^N/4$; in the stated small-target regime this implies $\ln(D/\varepsilon)\le4NC_{\rm test}(\zeta)$ when $\zeta>0$. Combining yields the lower bound even for two-point loci and zero noise. A locus of zero physical diameter has a zero-read exact estimator. The theorem with a diameter witness is equivalent to the stated asymptotic ordinary outer law (any two fixed proportional packing spacings have comparable packing numbers in the original three-coordinate chambers). Beyond this outer regime the exact-target variational price, not a universal explicit $x$ exponent, is the matching characterization.

The exact native Lean declarations are `native_outer_rate_upper` and `native_outer_rate_lower`, joined with floor and price in `native_O35_main`. `native_outer_diameter_matching` states the matching rate directly with the physical diameter, using the half-diameter witness and a factor 200 for the lower bound at $\varepsilon\le D_{\rm diam}/32$; `nativeDiameter_zero` proves zero-read recovery in the degenerate nonempty case. `O34Local_restrict` connects the original ambient premise to its restriction on the public locus.

## 6. The proposed sharp Shannon-capacity factor is false

Shannon capacity [11] controls a communication rate; the estimation-exponent distinction is the subject of [12]. The expected physical loss under a deterministic read cap differs from a constant-error-probability localization guarantee. A rare but large localization error contributes directly to expected loss and its probability must be controlled on the scale of the target tolerance. The likelihood-moment lower bound below exhibits a reliability cost beyond the Shannon-capacity multiplier.

Choose the native additive action gap $g(x,y)=(2x-1)/4+3(2y-1)/4$, with $u(1)=(1+g)/2$ and $u(0)=(1-g)/2$. It has four nonzero values $\pm1,\pm1/2$, both signs and sensitivity to each variable; choose $\lambda=1/10$. With graph $X\to Y$, take $b_0=1/4$, $b_1=3/4$ and $a=7/20+3t/10$, $0\le t\le1$. This is an admissible compact locus of diameter $D=3/10$. The O34 premise holds even on the ambient family for this utility: pure interventions setting one variable and leaving the other idle recover the native conditional means and the graph-dependent edge signature. The pure-score inverse estimate and rational midpoint anchor construction give the explicit ambient constants $L=1760$, $\delta_0=1$; a score difference $h$ at a pure profile yields a compatible-table regret lower bound $h/8$. The Lean proof checks the ambient hypothesis, not merely the scalar sublocus.

At $\delta=\zeta=0$, rational bisection of $t$ reaches worst expected physical loss at most $D/2^{k+1}$ in $k$ reads. For a rational cut $c\in[0,1]$, mix the profile (idle X, set Y=0), whose score is $-33/40+(3/20)t$, with the constant set-set profile having score $1$. The exact rational weight on the first is $1/(73/40-3c/20)$. Its sign locates the correct half; at a tie both possible halves contain $t$. Return the midpoint as the physical root, retaining the true graph and fixed child means.

For $\delta=0$, $\zeta=1/5$, take the persistent optimal deterministic clean table, including deterministic tie breaking. For any fixed private seed and any adaptive binary tree of depth $N$, let $L_h(t)$ be the likelihood of its transcript $h$ under root $t$. Each informative node has probabilities $1/5,4/5$ in some order. Idle fair bits only increase the fourth-root sum. Thus induction gives
$$
\sum_h L_h(t)^{1/4}\ge s^N,\qquad s=(1/5)^{1/4}+(4/5)^{1/4}.
$$

We can avoid a singular integral entirely. Use the uniform grid $t_i=i/M$ for $0\le i<M$, and clip the root coordinate of a leaf report to $[0,1]$ in the normalized scale; a wrong-graph report has loss one and still dominates $D|t_i-y_h|$. Set $d_{hi}=|t_i-y_h|+1/M$. The discrete smoothing bound $\sum_i d_{hi}^{-1/2}\le6M$ follows by grouping integer distances to the bucket containing $My_h$; each distance occurs at most twice and $1/\sqrt{k}\le2(\sqrt{k}-\sqrt{k-1})$. Twice applying Cauchy–Schwarz gives
$$
\left(\sum_i L_h(t_i)^{1/4}\right)^4\le36M^3\sum_i L_h(t_i)d_{hi}.
$$
Another two Cauchy–Schwarz inequalities over the $2^N$ leaf indices and the likelihood-moment bound show that the grid-average physical risk of every pure tree is at least
$$
D\left(\frac{\rho_*^N}{36}-\frac1M\right),\qquad
\rho_*=\frac{s^4}{8}=\frac{17+12\sqrt2}{40}.
$$
Integrating over the actual private randomization and letting $M$ tend to infinity gives the necessary bound $\varepsilon\ge D\rho_*^N/36$ for every unrestricted adaptive policy, with one persistent legal table in each world and the original joint physical loss.

The exact inequalities $0<\rho_*<1$ and $-\ln \rho_*<C_{\rm cap}(1/5)$ follow, for example, from $\rho_*>21/25$ and $\rho_*^5>3125/8192=\exp(-5C_{\rm cap}(1/5))$. Hence along the dyadic targets $\varepsilon_k=D/2^{k+1}$ the noisy cap satisfies
$$
N^*_{1/5}(\varepsilon_k)\ge
\frac{(k+1)\ln2-\ln36}{-\ln \rho_*},
\qquad N^*_0(\varepsilon_k)\le k.
$$
The asymptotic lower multiplier $\ln2/(-\ln \rho_*)$ is approximately $4.2424$, strictly greater than the proposed $\ln2/C_{\rm cap}(1/5)\approx3.5962$. Thus the exact leading reciprocal-Shannon slowdown is false in the original admissible model and an original noise setting. The matching order up to constants is not contradicted. This proof, including the actual bisection and unrestricted randomized noisy lower bound, is kernel checked.

## Appendix: verification and scope

This work was developed under the author’s direction with primary AI assistance from his personal OpenAI Dot agent, supported by the following author-reported interface labels: GPT-6.3-Astra, Google Antigravity (Helium, Neon and Gemini Carbon High), Anthropic Claude Opus, MathVision and Wolfram symbolic checks. See the accompanying provenance record for their roles and computational resources. The formal tools are Lean 4 [22], mathlib [23], and the alternate checker Lean4Lean [24]. The proof sources contain 95 Lean modules and 439 named declaration checks. A clean Linux rebuild using Lean 4.33.0 and pinned Mathlib succeeded, followed by a fresh Lean kernel replay. The exported transitive closure of the 439 checked declarations was also accepted by Lean4Lean (38,527 declarations in total). The dependency checks use only `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean is a reimplementation derived from Lean's kernel; it is not wholly independent. The repository includes pinned versions, replay instructions and verification receipts.

The principal declarations are:

- `native_O35_main`
- `native_matching_acquisition`
- `native_outer_diameter_matching`
- `native_shannon_multiplier_counterexample`
- `native_finite_LP_accuracy`
- `native_finite_sequence_accuracy`
- `native_sequence_exact`
- `native_exact_target_sequence_family`

The sequence-form refinement is supplementary. The 1,000-model computational experiment is reported separately and uses a fixed legal adversarial baseline, not a worst-case minimax optimizer.

The near-floor result is a matching variational characterization rather than a universal elementary exponent in excess risk. Whether that characterization resolves the intended crossover in Problem 5.3 remains a question for independent mathematical review. Formal proof acceptance establishes the stated declarations; it does not by itself establish that the formalization captures every intended aspect of the original question.




## References

### Direct antecedents and the model

**[1]** L. Levine. *Math for AI Safety: An Invitation for Mathematicians.* arXiv:2609.15289, 2026. [Preprint](https://arxiv.org/abs/2609.15289).

**[2]** Math for AI Safety. *Recovering world-models from behavior: finite-sample identifiability of causal models.* Research agenda MAIS-A2, 12 July 2026, especially Definition 5.1 and Problem 5.3. Authored by Claude Fable 5 under Lionel Levine’s direction and audited by GPT 5.6 Sol, as recorded in the agenda provenance. [Source](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/agendas/A2/MAIS-A2.tex); [provenance](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/agendas/A2/PROVENANCE.md).

**[3]** Math for AI Safety. *Finite-sample recovery of two-variable causal models (MAIS-O35).* Open-problem statement, 2026. [Pinned problem](https://github.com/Math-for-AI-Safety/MAIS/blob/52521e70372562461b1b3f91e7f39e25741c5171/open-problems/MAIS-O35.md).

**[4]** J. Richens and T. Everitt. *Robust agents learn causal world models.* ICLR, 2024. [arXiv:2402.10877](https://arxiv.org/abs/2402.10877).

**[5]** J. Richens, T. Everitt and D. Abel. *General agents need world models.* ICML, PMLR 267, 51659–51687, 2025. [Paper](https://proceedings.mlr.press/v267/richens25a.html).

**[6]** R. Sneiderman. *MAIS-O34: exact fibers, regret geometry, and a single graph-threshold program.* Public candidate contribution, MAIS issue #4, 3 August 2026, by Rob Sneiderman (@Robby955), with extensive use of Claude Fable 5 and Opus 5 as declared in the method note. [Discussion and manuscript](https://github.com/Math-for-AI-Safety/MAIS/issues/4).

**[7]** B. Haslam. *MAIS-O35: sharp regret threshold, Blackwell phase transition, and adaptive separation at $N=2$*, and follow-up on the Shannon factor. Public partial results, MAIS issue #51, 27 November 2026; Shannon-factor follow-up, 3 December 2026. [Initial discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/51); [follow-up](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-7385171298). [Pinned scalar counterexample](https://github.com/humanaiconvention/MAIS-O35/blob/f1efe0e17cb137142a878cba1f3a0e31f4f7eeef/scalar-capacity-counterexample.md).

**[8]** Seinari's AI-assisted research group (Talya and Sara). *MAIS-O35: the exact noisy error exponent for three causal probabilities, the regret floor, and the two-point risk.* Public proof note, 21 December 2026. [Pinned note and credits](https://github.com/seinari-ai/mais-lean/blob/9b9135b8b7c67a53d3542fa694b4e80abfb7a7a8/O35/PROOF_NOTE.md); [issue comment](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-7925253231).

### Sampling and statistical decision theory

**[9]** R. M. Karp and R. Kleinberg. *Noisy binary search and its applications.* 18th ACM–SIAM Symposium on Discrete Algorithms (SODA), 881–890, 2007. [Author's copy](https://www.cs.cornell.edu/~rdk/papers/karpr2.pdf).

**[10]** R. Waeber, P. I. Frazier and S. G. Henderson. *Bisection search with noisy responses.* SIAM Journal on Control and Optimization 51(3), 2261–2279, 2013. [DOI](https://doi.org/10.1137/120861898); [author’s copy](https://people.orie.cornell.edu/pfrazier/pub/2013_WaeberFrazierHenderson.pdf).

**[11]** C. E. Shannon. *A mathematical theory of communication.* Bell System Technical Journal 27(3), 379–423 and 27(4), 623–656, 1948. [Part I](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x); [Part II](https://doi.org/10.1002/j.1538-7305.1948.tb00917.x).

**[12]** N. Merhav. *Exponential error bounds on parameter modulation-estimation for discrete memoryless channels.* IEEE Transactions on Information Theory 60(2), 832–841, 2014. [DOI](https://doi.org/10.1109/TIT.2013.2290119); [preprint](https://arxiv.org/abs/1212.4649).

**[13]** J. Zhang, J. Tian and E. Bareinboim. *Partial counterfactual identification from observational and experimental data.* ICML, PMLR 162, 26548–26558, 2022. [Paper](https://proceedings.mlr.press/v162/zhang22ab.html).

**[14]** J. L. Montiel Olea, C. Qiu and J. Stoye. *Decision theory for treatment choice problems with partial identification.* The Review of Economic Studies 93(6), 3981–4011, 2026. [DOI](https://doi.org/10.1093/restud/rdag015); [preprint](https://arxiv.org/abs/2312.17623v3).

**[15]** Y. Zhu, J. Shao, D. Liu and X. Hu. *Resolution Is Not Accessibility: Coupled Minimax Risk for Reduced Statistical Experiments.* arXiv:2611.02914v1, 2 November 2026. [Preprint](https://arxiv.org/abs/2611.02914v1).

**[16]** Y. Polyanskiy and Y. Wu. *Dualizing Le Cam’s method for functional estimation, with applications to estimating the unseens.* arXiv:1902.05616v2, revised 2021. [Preprint](https://arxiv.org/abs/1902.05616v2).

**[17]** J. Stoye. *Minimax regret treatment choice with finite samples and missing outcome data.* Proceedings of the Fifth International Symposium on Imprecise Probability: Theories and Applications (ISIPTA), 2007. [Proceedings](https://isipta07.sipta.org/proceedings/025.html).

### Mathematical tools used in the proof

**[18]** Yu. V. Prokhorov. *Convergence of random processes and limit theorems in probability theory.* Theory of Probability and its Applications 1(2), 157–214, 1956. [DOI](https://doi.org/10.1137/1101016); [paper](https://www.mathnet.ru/eng/tvp4997).

**[19]** B. von Stengel. *Efficient computation of behavior strategies.* Games and Economic Behavior 14(2), 220–246, 1996. [DOI](https://doi.org/10.1006/game.1996.0050).

**[20]** W. Hoeffding. *Probability inequalities for sums of bounded random variables.* Journal of the American Statistical Association 58(301), 13–30, 1963. [DOI](https://doi.org/10.1080/01621459.1963.10500830).

**[21]** R. T. Rockafellar. *Convex Analysis.* Princeton University Press, 1970, §11 (separation theorems). [Book](https://doi.org/10.1515/9781400873173).

### Formal verification

**[22]** L. de Moura and S. Ullrich. *The Lean 4 theorem prover and programming language.* CADE-28, LNCS 12699, 625–635, Springer, 2021. [Paper](https://doi.org/10.1007/978-3-030-79876-5_37).

**[23]** The mathlib Community. *The Lean mathematical library.* 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP), 367–381, 2020. [DOI](https://doi.org/10.1145/3372885.3373824); [arXiv:1910.09336](https://arxiv.org/abs/1910.09336).

**[24]** M. Carneiro. *Lean4Lean: Verifying a Typechecker for Lean, in Lean.* TYPES 2025, LIPIcs 384, 2:1–2:23, Schloss Dagstuhl, 2026. [Proceedings](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TYPES.2025.2); [arXiv:2403.14064v3](https://arxiv.org/abs/2403.14064v3).

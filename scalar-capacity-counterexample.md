# MAIS-O35: A scalar counterexample to the Shannon-capacity multiplier

Benjamin Haslam · Human-directed research with AI assistance from OpenAI GPT, Google Antigravity/Gemini, and Academia Co-scientist. This note isolates the converse from *The sharp noisy recovery exponent for a scalar causal model*.

Can noisy answers cost more than the reciprocal of Shannon capacity when the goal is small **expected** reconstruction error? Yes, even for one unknown parameter. A rare run with a large estimation error can matter more here than it does in a fixed-rate decoding guarantee.

## Example and result

Use the experiment in [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md) and the model from [issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51): known graph $X\to Y$, known child probabilities $(1/4,3/4)$, parity utility, and $\lambda=1/8$. Let the unknown root probability $a=P(X=1)$ range over $[1/4,3/4]$. Set regret to zero. The analyst can randomize privately and ask adaptive rational intervention mixtures. Each sampled action is independently flipped with probability $\zeta$.

Let $n_\zeta(\varepsilon)$ be the smallest deterministic maximum query budget that guarantees worst-case expected absolute root error at most $\varepsilon$, against any admissible response family. Write $H_2$ for binary entropy in bits. Then

```math
n_0(\varepsilon)=\log_2(1/\varepsilon)+O(1),\qquad
\liminf_{\varepsilon\downarrow0}\frac{n_\zeta(\varepsilon)}{\log_2(1/\varepsilon)}
\ge \frac{1}{C_1(\zeta)}
> \frac{1}{1-H_2(\zeta)}\quad (0<\zeta<1/2),
```

where $C_1(\zeta)=-\log_2(1/2+\sqrt{\zeta(1-\zeta)})$. Thus the proposed universal multiplier fails on a positive-dimensional locus. This note proves the lower bound needed for that counterexample; it does not claim the matching noisy upper bound or settle the two-point adaptive problem.

## Proof

**Noiseless benchmark.** The intervention that leaves $X$ alone and fixes $Y=0$ has action-one gap $2a-1$. The hard pins supply constant gaps $+1$ and $-1$. For any rational threshold $c\in(0,1)$, give the first intervention weight $1/(2\max(c,1-c))$ and put the remaining weight on the anchor that makes the gap zero at $a=c$. The resulting gap is $(a-c)/\max(c,1-c)$. Rational bisection halves the current interval; either answer at a tie keeps the truth. Conversely, under a deterministic optimal tie convention, a fixed private seed and an $n$-query tree give at most $2^n$ reported values. Under the uniform prior, the chance of landing within $2\varepsilon$ of the truth is at most $`2^n\,4\varepsilon/|I|`$, where $I=[1/4,3/4]$. A risk guarantee at most $\varepsilon$ makes that chance at least $1/2$ by Markov's inequality, even after averaging over seeds. This proves the benchmark.

**Noisy converse.** All logarithms below are in base two. Fix the same deterministic optimal response convention, which is admissible at zero regret, and pad any stopping rule to its deterministic cap. Suppose for arbitrarily small $\varepsilon$ a policy attains risk at most $\varepsilon$ in $n\le L/b$ queries, where $L=\log_2(1/\varepsilon)$ and $b>C_1(\zeta)$. For an auxiliary flip probability $\pi\in(\zeta,1/2)$ let $D_2(\pi\Vert\zeta)$ be the binary relative entropy in bits. Choose $\pi$ and $\rho\in(0,1)$ with

```math
\frac{1-H_2(\pi)}{b}<\rho<1-\frac{D_2(\pi\Vert\zeta)}{b}.
```

The calculation below verifies such a choice.

Pack the root interval with spacing $2\varepsilon^\rho$ and draw a uniform index from the resulting $M$ points, so $\log_2 M=\rho L+O(1)$. Nearest-index decoding of the estimate has physical error probability at most $\varepsilon^{1-\rho}$. Also $n\to\infty$ along the proposed sequence, since a tree with $n$ binary answers can decode at most $2^n$ indices per seed.

Under a reference law $Q$, the index and private seed are unchanged but the observed outputs are independent fair bits. The decoding success probability under $Q$ is $1/M$. Under the auxiliary law $P_\pi$, the flip count $F$ has law $\operatorname{Bin}(n,\pi)$, even for adaptive queries. The likelihood ratio to the fair law is

```math
\log_2(dP_\pi/dQ)=(n-F)\log_2(2(1-\pi))+F\log_2(2\pi).
```

Thus for each fixed $\tau>0$, except on an event of auxiliary probability $o(1)$, that log ratio is at most $n(1-H_2(\pi)+\tau)$. The auxiliary success probability is at most $o(1)+2^{n(1-H_2(\pi)+\tau)}/M=o(1)$ for sufficiently small $\tau$.

The same flip count gives $\log_2(dP_\pi/dP_\zeta)\le n(D_2(\pi\Vert\zeta)+\tau)$ off another auxiliary event of probability $o(1)$. Transferring the auxiliary error event back to the physical law gives error probability at least $(1-o(1))2^{-n(D_2(\pi\Vert\zeta)+\tau)}$. The second strict inequality for $\rho$ makes this larger than $\varepsilon^{1-\rho}$ for sufficiently small $\varepsilon$. This contradiction applies to arbitrary adaptive rational mixtures, not just threshold queries.

**Choice of auxiliary channel.** The function $1-H_2(\pi)+D_2(\pi\Vert\zeta)$ is strictly convex. Its derivative is $2\log_2(\pi/(1-\pi))-\log_2(\zeta/(1-\zeta))$. Its minimum occurs at $\pi=\sqrt{\zeta}/(\sqrt{\zeta}+\sqrt{1-\zeta})\in(\zeta,1/2)$ and equals $C_1(\zeta)$. This gives the interval for $\rho$. Since the derivative at $\pi=\zeta$ is strictly negative, the minimum is strictly less than $1-H_2(\zeta)$, as claimed.

This proof uses no numerical certificates or companion files.

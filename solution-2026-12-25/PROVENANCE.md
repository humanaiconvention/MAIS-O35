# Research provenance and compute

**Author and research direction:** Benjamin Haslam.

**Primary AI research assistant:** My personal OpenAI Dot agent, working through ChatGPT and Codex. It carried out the primary AI-assisted mathematical development, synthesis, implementation, numerical testing, Lean formalization, drafting and revision under my direction. I selected research questions, evaluated interim results, provided guidance and coordinated additional independent AI research passes. The final mathematical statements and artifacts are offered for independent review.

## Supporting AI systems and research tools

The historical provider usage and workstation specifications below are author-reported; they are not independently authenticated by the proof or replay receipts.

The following systems were used during the O35 research or review. Model names are the names shown in the respective interfaces or recorded in research transcripts; product labels and reasoning settings are not necessarily verifiable backend model version identifiers.

| Provider or platform | Model or interface label used | Role |
| --- | --- | --- |
| OpenAI | Personal Dot (ChatGPT/Codex); GPT-6.3-Astra, including Medium and Very High; additional ChatGPT research sessions | Primary work, mathematical development, formalization, implementation, cross-checking and review. |
| Google Antigravity | Helium, Neon, and Gemini Carbon High | Alternative derivations, native compatibility and acquisition-price diagnostics, solution audit, and final independent AI-assisted referee pass. |
| Anthropic | Claude Opus, including research passes through Academia | Independent mathematical approaches and proof checks. |
| MathVision | MathVision, including Extra High reasoning | Independent mathematical derivations, scope checks and critique. |
| Wolfram | Wolfram symbolic mathematics tools | Selected algebraic, analytic and numerical checks. |

The AI reviews are not human peer review. The individual internal backend revisions and all historical session identifiers were not consistently recorded, so no exhaustive version-level attribution is claimed. The listed systems did not necessarily all contribute a theorem retained in the final proof; their work included exploration, refutation and verification.

## Computational resources and reproducibility

Author-reported workstation specifications for the local research and empirical runs:

- Intel Core i5-9600K, nominal 3.70 GHz, six cores / six logical processors.
- NVIDIA GeForce RTX 2080, 8 GiB video memory (8,192 MiB reported).
- Approximately 32 GiB installed system RAM (31.85 GiB reported usable), Windows x86-64.
- Node.js v22.20.0 for the local empirical simulation.

The CPU ran the original 1,000-model empirical companion and the expanded 2,860-condition sweep, with six-way CPU parallelism used for the full-sweep replay. The GPU was useful for earlier exploratory numerical stress tests and batched optimization. It is not required for the released simulation, exact arithmetic checks, or proof verification. Additional exploratory work used cloud notebook accelerators; no released quantitative result is attributed to an undocumented GPU timing or memory measurement.

The archive does not record peak resident RAM or GPU memory per benchmark; the capacities above are hardware specifications, not measured memory consumption. No timing or performance-comparison claim is made. A separate Linux CPU replay (Node.js v24.24.0) reproduced all 2,860 rows and 520 fitted records. A subsequent AI-assisted review also reproduced the empirical runs on the local Windows workstation. See the [empirical documentation](empirical/README.md) and [full replay receipt](empirical/noise-sweep-full-replay-receipt.json).

The mathematical result is supported by the written proof and exact Lean source, not by model votes or simulation. The formalization uses Lean 4.33.0 and the pinned Mathlib revision, with fresh Lean kernel and Lean4Lean export checks as described in [verification/INDEPENDENT-VERIFICATION.md](verification/INDEPENDENT-VERIFICATION.md). The figures and interactive workbench are reproducible CPU artifacts. These formal and computational checks must be distinguished from acceptance of the candidate as a solution to the intended mathematical problem.

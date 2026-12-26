# O35 empirical companion: reproducible independent replication

This is the official A2 computational project using one fixed generated utility and 1,000 sampled native models. It is an independent replication of the earlier empirical baseline, not the identical earlier model sample. It is separate from the variational mathematical solution candidate and is not a minimax proof.

For hardware, AI assistance and compute provenance, see [PROVENANCE.md](../PROVENANCE.md).

Source specification: https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex (Section 5, computational project) and https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md.

## Reproduce

Use Node.js (no dependencies):

`node run.cjs > reproduced-results.json`

The four distributed CSV tables can be regenerated from the archived JSON outputs without rerunning sampling:

```sh
python3 export_csv.py /tmp/o35-csv
for f in curves.csv budget-exponents.csv parameter-exponents.csv noise-sweep-curves.csv; do
    cmp "$f" "/tmp/o35-csv/$f"
done
```

All four exported files matched the archived tables byte for byte in the release check. The parameter fits use ordinary least squares on natural-log coordinates, keeping positive responses and parameter values, with blank $R^2$ for a constant response.

The seed is 35122026, using the specified 32-bit Mulberry PRNG. The utility was sampled by drawing eight uniform values, rounding to three decimal places, and rejecting until the specified margin tests pass. One utility draw was required. Graph counts: 490 forward and 510 reverse. Parameters are sampled uniformly with rejection of weak child edges. Utility data and exact configuration are in results.json. The full exact-mean inversion test passed on all 1,000 models (maximum numerical error 2.22e-16).

The analyst estimates each of the 12 nonconstant profile gaps by rational hard-anchor mixture bisection; reconstructs each candidate graph from pinned-profile score contrasts and selects the smaller full-profile maximum residual. All queries are chosen from the observed bit counts and public parameters. In no-noise optimal tests, the search stops refining after 40 bits per profile; this finite-resolution plateau is not an information-theoretic limit. Other tests allocate at most the declared cap across repeated-majority steps. The adversarial family uses the persistent regret-legal mean closest to 1/2 and does not maximize the complete estimator risk; it is a deliberately confusing baseline, not a claimed worst-case adversary. Boltzmann uses logistic(β times score). Each stochastic observed action is sampled and independently corrupted. Every table uses the original graph-mismatch cost 1 and otherwise maximum parameter-coordinate error.

The agenda leaves the numerical δ and β grids unspecified. We declare δ={.0001,.001,.01,.05}, β={1,4,16,64,256}, in addition to optimal δ=0. Noise settings and all 11 budgets exactly follow the agenda. There are 330 condition-budget rows, 330,000 model runs, 60 paired log-log budget fits, and 132 parameter-vs-error fit rows.

## Recovery curves

![Median and 95th-percentile recovery error for the optimal baseline and all four positive-regret levels, at each specified noise level.](../figures/empirical-regret.png)

![Median and 95th-percentile recovery error for the optimal baseline and all five Boltzmann inverse temperatures, at each specified noise level.](../figures/empirical-boltzmann.png)

Both figures plot the original rows of `curves.csv` on the same logarithmic axes; there are no fitted curves or extrapolated values. The noiseless optimal plateau is the finite numerical search resolution, not a theoretical limit. See [figure source and reproduction](../figures/README.md).

## Main final-cap results

|Agent|Parameter|Noise|Median|95th percentile|Wrong graph fraction|
|---|---:|---:|---:|---:|---:|
|optimal|0|0|4.8525e-13|7.9155e-13|0.000|
|optimal|0|0.05|0.0004433|0.00073823|0.000|
|optimal|0|0.2|0.0004433|0.00073823|0.000|
|adversarial|0.0001|0|0.00065246|0.001264|0.000|
|adversarial|0.0001|0.05|0.00064012|0.0012427|0.000|
|adversarial|0.0001|0.2|0.0006692|0.0012657|0.000|
|adversarial|0.001|0|0.0033708|0.0072262|0.000|
|adversarial|0.001|0.05|0.003496|0.0073244|0.000|
|adversarial|0.001|0.2|0.0034782|0.007621|0.000|
|adversarial|0.01|0|0.031655|0.070755|0.010|
|adversarial|0.01|0.05|0.032188|0.071702|0.008|
|adversarial|0.01|0.2|0.035055|0.07741|0.010|
|adversarial|0.05|0|0.17335|1|0.279|
|adversarial|0.05|0.05|0.19175|1|0.316|
|adversarial|0.05|0.2|0.19224|1|0.299|
|Boltzmann|1|0|0.23124|1|0.370|
|Boltzmann|1|0.05|0.32167|1|0.442|
|Boltzmann|1|0.2|0.48945|1|0.464|
|Boltzmann|4|0|0.056514|1|0.106|
|Boltzmann|4|0.05|0.061285|1|0.106|
|Boltzmann|4|0.2|0.099431|1|0.207|
|Boltzmann|16|0|0.01414|0.032857|0.001|
|Boltzmann|16|0.05|0.016268|0.039609|0.000|
|Boltzmann|16|0.2|0.024126|0.056041|0.011|
|Boltzmann|64|0|0.0038636|0.0083104|0.000|
|Boltzmann|64|0.05|0.0042661|0.010065|0.000|
|Boltzmann|64|0.2|0.0060667|0.016366|0.000|
|Boltzmann|256|0|0.0012551|0.0028822|0.000|
|Boltzmann|256|0.05|0.00137|0.0029705|0.000|
|Boltzmann|256|0.2|0.0018058|0.0041593|0.000|

## Interpretation

For optimal behavior, exact noiseless bisection is exponential in reads until numerical resolution. Noisy repeated-majority bisection gives approximately inverse-budget median scaling in the final five tested budgets (fitted exponents 0.983 and 1.050 at noise .05 and .2). The identical final errors at these noise levels reflect overprovisioned repetitions and the same finite discretization, not an absence of noise cost. Against the least-directional legal agent at δ=.001, final medians remain around .0034–.0035 and late-budget slopes flatten. Boltzmann β=64 yields late-budget median exponents around .51–.58, consistent with a regression-like finite-sample regime. When graph error causes the 95th percentile to equal one, log-log fits can be misleading. All fitted slopes are descriptive for this finite design, not minimax asymptotic exponents. No universal cap or complete mathematical near-floor power law is inferred.

## Files

- run.cjs: self-contained simulator and budget-slope fitting.
- results.json: complete output from the original CPU execution.
- curves.csv: 330 rows with both required error quantiles, mean, graph error, and actual maximum reads.
- budget-exponents.csv: 60 rows, each with all-budget and final-five slopes and R².
- parameter-exponents.csv: descriptive log-log slopes against δ or β at each noise and budget. Positive δ slopes and negative β slopes imply the expected trends. A saturated percentile need not have a meaningful fitted exponent.

Verification: the complete results.json was reproduced byte-for-byte by independently running run.cjs on Linux. SHA-256 of results.json: 23f454ed98e4a7117bb38ba045671a42ec7d08adcc100bbcedf8eacafec0dd85. All 330 rows and 60 budget-fit groups passed validation.

Companion computational experiment; not peer reviewed.

## Supplementary noise sweep

The prescribed computational project above is unchanged. To inspect the response to noise more closely, we additionally ran all ten original response families on the same 1,000-model sample, all eleven read caps, and 26 independent flip settings from 0% to 25% in one percentage-point increments. This is **2,860 condition-budget rows (2,860,000 model runs)**; 25% is supplementary, not a requirement of the original empirical task.

![Measured 3D median noise response for three representative settings; all ten settings are in the data.](../figures/noise-surface-median.png)

![Measured 3D 95th-percentile noise response; all ten settings are in the data.](../figures/noise-surface-p95.png)

The original 0%, 5% and 20% random seed indices were preserved, and all 330 corresponding rows agree exactly with the original results. A separate Linux replay of the optimal and regret-0.01 families agrees exactly with all 572 corresponding supplementary rows. The other eight families were computed on the local CPU and their original anchor rows verified. The surfaces show three representative families only; the complete data are provided. The triangulated facets linearly connect measured grid points in log-error coordinates and are not a fitted continuous risk law. Narrow colored bands are clipped directly from those same triangles at the original noise slices, not overlaid curves. In particular, the 0% optimal estimator uses noiseless bisection while positive-noise cases use repeated majorities. The noiseless curve is shown separately, not joined to the noisy surface, and its late-budget plateau is numerical.

Files:

- `noise-sweep.cjs`: the original simulator with an expanded noise grid and optional selection of response-family indices (0–9, in the original order).
- `noise-sweep-results.json` and `noise-sweep-curves.csv`: all 2,860 rows.
- `noise-sweep-crosscheck.json`: independently rerun 572 rows.
- `verify_noise_sweep.py`: checks grid, read caps, error ranges, official anchors, independent repeat and CSV agreement.

Reproduce all rows, or the independently repeated subset:

```sh
node noise-sweep.cjs > replay-all.json
node noise-sweep.cjs 0,3 > replay-two.json
python3 verify_noise_sweep.py replay-all.json replay-two.json
```

The data are descriptive, not a proof of a minimax noise multiplier or a theoretical read cap.

### Full independent replay

A subsequent independent Linux execution (Node.js v24.24.0) repeated **all 2,860 condition-budget rows and all 520 fitted records** across the ten original response families, corresponding to 2,860,000 model runs. All recorded values matched exactly, including the original three noise settings. The [replay receipt](noise-sweep-full-replay-receipt.json) records per-family raw-output hashes, and the complete check can be repeated with:

```sh
python3 empirical/replay_noise_sweep.py --workers 6
```

Run the full-replay command from the release directory; the earlier two-family crosscheck is a distinct validation. The figure scripts were executed in a fresh Linux directory: the three 3D PNGs matched pixel for pixel and their SVGs byte for byte. The Astra referee separately reported matching decoded pixels on Windows with different file serialization. These checks establish reproducibility of the supplied simulator and figures, not minimax optimality or peer-reviewed theorem adequacy.

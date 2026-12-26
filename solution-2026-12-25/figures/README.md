# Figures

- **Ambiguity floor:** an explanatory diagram of the exact pair argument from Section 2 of the solution note. The intervals and physical positions are schematic, not empirical measurements. The full result also covers mixed graph fibers.
- **Regret-bounded recovery:** median and 95th-percentile loss from the 1,000-model computational companion for the optimal baseline and each of the four tested positive regrets.
- **Boltzmann recovery:** the same metrics for the optimal baseline and each of the five tested inverse temperatures.

The empirical plots cover all 330 unique condition-budget rows in `empirical/curves.csv` (the optimal baseline appears in both plots). Each line connects actual observed quantiles across the 11 tested read caps. The legal adversarial baseline chooses the allowed mean closest to one-half; it is not a minimax optimizer. The theoretical ambiguity floor and variational read-bound theorem cannot be inferred from the plotted finite-sample results.

Reproduce from the release directory with Python 3, NumPy and Matplotlib 3.10.8. The released Linux plotting environment used NumPy 2.3.5; Windows referee replay used NumPy 2.2.6 with the same Matplotlib. Platform and library differences may change encoded bytes without changing pixels:

```sh
python3 figures/make_figures.py
```

PNG versions are provided for viewing and SVG versions for scalable typesetting. Compare decoded pixels for cross-platform raster reproduction; SVG generator metadata, marker IDs, signed zero and newline conventions can vary. The separate Windows Astra review reported matching decoded pixels for all six PNGs, with SVG serialization differences.

## Three-dimensional supplements

- [Native report geometry](native-report-geometry.png): two actual admissible same-graph models, `(.46,.25,.75)` and `(.54,.25,.75)`, with regret `δ=.03` and shifted parity gap `g(x,y)=3(2x−1)(2y−1)/4+(2y−1)/4`. Use utilities `u(1)=(1+g)/2`, `u(0)=(1−g)/2`, and `λ=1/4`. The script checks all 16 pure-profile score differences with exact rational arithmetic; their maximum is `4δ=.12`. Every mixture's difference is therefore at most `4δ`. If two scores have opposite signs with magnitudes `u,v>0`, the legal intervals overlap whenever `uv/(u+v)≤δ`; this holds because `uv/(u+v)≤(u+v)/4≤δ`. Scores of the same sign have a common optimal action. Thus both native truths admit a common complete legal table. Their physical distance is `.08`, so their minimax floor is `.04`; the intersection of the two radius-.04 max-norm balls is exactly the report face shown. This is a deterministic same-graph illustration, not a claim about the support of all optimal randomized reports or about every compact locus.
- [Median noise surface](noise-surface-median.png) and [95th-percentile noise surface](noise-surface-p95.png): three representative slices of the complete 0%–25% supplementary experiment. The narrow colored bands mark the original 0%, 5% and 20% settings (width 0.52 percentage points, clipped at the domain boundary); their centerlines are the exact measured grid slices. The bands are planar subdivisions of the same triangle mesh as the surface, not separate overlays. The script checks coplanarity and conservation of projected area for each triangle. Dashed guides at the final read cap project each original noise slice onto its matching axis tick, with endpoints verified against the measured data. Surface facets connect measured points in logarithmic error coordinates, without fitting or extrapolating. Vertical scales differ by panel. The optimal response at 0% noise uses a distinct noiseless algorithm, so its measured line is shown separately, with no artificial surface joining it to the noisy estimator. The PNGs are 5,848 × 2,550 pixels; vector SVGs remain scalable.

The second plotting script reads the verified supplementary results and creates these figures:

```sh
python3 figures/make_noise_figures.py
```

See [noise sweep reproduction and validation](../empirical/README.md#supplementary-noise-sweep) for details.

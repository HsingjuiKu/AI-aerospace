# Question 1 numerical inputs

Run the project from the `Question1` directory. The replay in
`Ascent/Numerics.lean` uses only Lean's standard library and these seven CSVs.
Each file has one header line. Values are finite decimal numbers in
row-major order. The export uses non-exponential decimals that round-trip to each
archived binary64 value. All indices below start at zero.

| File | Shape | Contents |
| --- | ---: | --- |
| `jacobian.csv` | 15 × 29 | Working-set Jacobian `J` in scaled coordinates. Column names give the variable order. The first four rows concern altitude, speed, flight-path angle and inclination. |
| `tangent.csv` | 29 × 14 | Tangent basis `Z`. Rows follow the design variable order. The columns define the coordinates used by the gradient, step and Hessian. |
| `base.csv` | 29 × 3 | Variable scale, design point `z0` and corrected base point `zb`. The first scale is 1,000 kg. |
| `hessian.csv` | 14 × 14 | Symmetric pullback Hessian `Hp` at difference step 0.012, in kg per squared chart coordinate. |
| `directions.csv` | 14 × 3 | Retracted gradient `gR`, trial vector `s_qp` and sorted eigenvalues `eig_024`. The final column is a separate spectrum at step 0.024. Its eigenvectors were not archived. |
| `chart.csv` | 561 × 9 | Cartesian coordinates `Aa,Bb`, observed and archived modeled gains `pay,model` in kg, four signed slacks `s_q,s_nx,s_ats,s_other` and active residual `resid`. The 17 x positions vary fastest within each of the 33 y rows. |
| `trial.csv` | 21 × 4 | Step fraction `frac`, archived gain `gain_vs_zstar` in kg, smallest slack `slack` and active residual `gA`. |

## How the replay uses these values

The code diagonalizes the Gram matrices and the 0.012 Hessian by Jacobi
rotations. It recomputes the tangent projection of the payload derivative
as `gJ = 1000 * Z[0,:]` and compares it with the archived `gR`. The chart's
x axis follows the unit trial direction. The y axis follows the lowest
eigenvector after orthogonalization against x. Its sign is fixed by requiring
a positive component along `phi_g`, design coordinate 12.

The modeled gain includes the offset `1000 * (zb[0] - z0[0])` when comparing
with the original design. Linear, rank-five and full predictions all use the
same gradient. The archived model column is a cross-check of the rebuilt
quadratic surface. Error summaries weight every sampled node equally. The
nonuniform grid makes a passing-node fraction different from an area fraction.

A chart node passes if all four slacks are nonnegative. On the separate trial
line the last sample has a slightly negative slack. The replay reports it
separately from the best passing grid node. These checks concern archived
local derivatives and retracted samples. They do not integrate a trajectory
or prove a global optimum.

## Provenance

The first six files are direct exports from `metrics.npz` in the HippaLove
replication archive. The trial table comes from the `line` array in
`audit_inputs.json`. The source SHA-256 digests are

```text
49cab4800f60e7b9e84235720a643d9eb6bffb711e51d394e3ce44f1908cda14  metrics.npz
bf6d8d2db3e64d94f3304376529771b97596b0a5703df0d9fdd0f0e1e7a90076  audit_inputs.json
```

The executable checks a 64-bit FNV-1a fingerprint for each CSV after
normalizing line endings. These fingerprints detect accidental edits.

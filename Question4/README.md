# Question 4 · Optimal schedules with a fixed observation order

**HippaLove Team** · AI + Aerospace · Lean 4.24.0

The submitted schedule contains 11,443 observations of 4,848 targets. How much can their endpoints move while preserving the score? This package reconstructs the constraints, solves an integer flow problem, computes the optimal face and generates alternative schedules that attain individual duration extrema.

## Run

[Reference output and proof audit](RESULTS.md)

Install the pinned [Lean toolchain](https://lean-lang.org/install/) with Lake. From the directory containing this README run

```sh
lake build
lake exe question4
lake env lean Tests.lean
```

A successful main run ends with `PASS | Question 4`. Everything runs locally with the Lean standard library. The tests exercise invalid certificates and small graph instances, then print the logical dependencies of selected proofs.

To maximize or minimize one visit's duration while preserving the full fixed-order score, choose a zero-based row ID and a new output file.

```sh
lake exe question4 --maximize 4782 longest.csv
lake exe question4 --minimize 4782 shortest.csv
```

Row 4782 can last from 124 through 212 seconds. Each CSV gives the start and end displacement and realized duration for every row in `Data/intervals.csv`. The solver verifies every original inequality, the fixed origin and the total score before writing the CSV. It refuses to overwrite an existing path. These two commands solve separate extremum problems. Maxima for multiple visits can conflict.

## What the certificate establishes

Fix the selected observations, their assigned windows, the station order and the revisit order. An observation with duration $d_i$ and weight $w_i$ contributes $w_i(d_i+60)$ integer units. There are 300 units per score point. The constraints cover window boundaries, durations of 120 to 240 seconds, station separations of 30 seconds and revisit separations of 172,800 seconds. See the [data dictionary](Data/README.md) for all six arc blocks.

An arc $u\to v$ requires $x_v-x_u\ge b_{uv}$. Let $x^*$ be the submitted times. A displacement $\delta$ is feasible precisely when

$$
\delta_u-\delta_v \le r_{uv},\qquad
r_{uv}=x_v^*-x_u^*-b_{uv}\ge0,\qquad \delta_{\mathrm{anchor}}=0.
$$

The score coefficient $c$ is $-w_i$ at each start and $+w_i$ at each finish. Assign nonnegative multipliers $\lambda$ to tight arcs. If their net outflow at each vertex equals $c$, then the gain from any feasible displacement obeys

$$
c^\mathsf{T}\delta
=\sum_{u\to v}\lambda_{uv}(\delta_u-\delta_v)
\le\sum_{u\to v}\lambda_{uv}r_{uv}=0.
$$

[Model.lean](Observation/Model.lean) checks a supplied certificate with 16,396 positive entries. [Flow.lean](Observation/Flow.lean) builds a new one using level graphs and blocking flows. A super-source supplies each finish with its weight and each start sends its weight to the sink. The flow reaches 47,281. The weighted exposure is 9,172,058 units and the selection bonus is 2,836,860. Together they certify **12,008,918 / 300 = 40,029.726666… points** for this fixed order.

## Two faces of the same polyhedron

Keeping every tight inequality at equality gives the smallest face through the submitted schedule. Each weakly connected component of this active graph translates as a unit. The anchor removes one degree of freedom. The resulting 28-dimensional face has 22 independent scalar intervals and three coupled pairs. [Faces.lean](Observation/Faces.lean) checks the factorization and counts 17,616,068,464,435,482,964,170,688,985,825,280,000 integer points by summing over each pair and multiplying independent counts.

A zero-cost move only needs equality on the positive multiplier support. Add the reverse of each such arc to the tight graph, then contract its strongly connected components. Zero-length paths in both directions force identical shifts. Across distinct components the topological rank divided by the number of components produces a strictly positive slack. The executable checks this witness on the original edges after clearing denominators.

| Reconstructed quantity | Value |
| --- | ---: |
| Original inequalities / tight at submission | 63,800 / 22,965 |
| Tight throughout the optimal face / released | 16,493 / 6,472 |
| Strong components including the anchor | 6,443 |
| Optimal-face dimension | 6,442 |
| Independent non-anchor sinks | 1,937 |
| Exposure map rank / translation kernel dimension | 6,159 / 283 |
| Fixed / translating / variable-duration observations | 1,435 / 2,813 / 7,195 |

Each non-anchor sink can move one second later. Checking the worst edge loss over all subsets of sinks gives at least $2^{1937}$ distinct integer optima. On the exposure graph, each observation joins its start group to its end group. Equal shifts on every connected component leave all durations unchanged. Its 284 components give 283 such independent translations. Verifying zero net incidence separately for each weight class also establishes conservation of total exposure within that class.

## Optimizing a single duration

Let $D(i,j)$ be the shortest directed path length in the contracted graph, with the original slacks as edge lengths. If $A$ and $B$ are the start and end groups, summing inequalities along paths gives

$$
d_i-D(A,B)\le d'_i\le d_i+D(B,A).
$$

For source $s$, the shift $\delta_k=D(s,\mathrm{anchor})-D(s,k)$ satisfies every edge by the triangle inequality. Choosing $s=B$ attains the maximum. Choosing $s=A$ attains the minimum. The theorem `duration_iff` also covers the intermediate integer values. [Ranges.lean](Observation/Ranges.lean) computes all bounds. The two anchor distance tables already account for paths through the anchor. A bounded search checks for shorter paths avoiding it. Of the 7,195 flexible durations, 2,843 can only decrease, 3,116 can only increase and 1,236 can move in both directions.

The executable also extracts a three-coordinate factor containing eight visits. Its feasible integer shifts satisfy $0\le x\le y\le84$ and $x\le z\le50$. The program enumerates 221,085 triples and checks the result against $\sum_{x=0}^{50}(85-x)(51-x)=90{,}610$. The two varying durations are $124+z$ and $209-z$. Their equal weights conserve the factor score of 10,359 units. In this factor the first duration reaches 174 seconds. Allowing all other groups to move extends its upper bound to 212 seconds.

## Proofs and scope

[Proofs.lean](Observation/Proofs.lean) develops the general integer results below. [Examples.lean](Observation/Examples.lean) applies the certificate to a two-visit instance and proves the eight-visit score identity and lattice sum.

| Statement | Lean declaration in `Observation.Proofs` |
| --- | --- |
| Balance gives an exact dual gap and an optimality certificate | `dual_gap`, `certified_optimal` |
| Characterization of optimal shifts and rigid pairs | `optimal_shift_iff`, `rigidity_iff` |
| Distances attain the entire integer interval | `difference_iff`, `duration_iff` |
| Topological rank opens precisely the crossing arcs | `scaled_rank_slack` |
| Exposure is conserved on balanced projected graphs | `exposure_conserved`, `cycle_exposure` |
| Pricing and dynamic programming across target choices | `Pricing.lagrange_bound`, `Pricing.chain_bound`, `Pricing.schedule_upper_bound` |

The generic proofs are checked by Lean. The full data run performs integer computations and checks the witnesses at run time. The result on the fixed order is exact. Selecting other visits, windows or orders defines a larger problem. [Bounds.lean](Observation/Bounds.lean) reads anonymous histograms and separates the gap to the recorded upper bound of 42,223.84 points into the unused-capacity and target-chain terms. Rebuilding that global bound from the original choice set would require the unaggregated target windows. This package includes the recorded bound, its decomposition and the underlying pricing theorems.

Original code and documentation use the [MIT license](LICENSE).

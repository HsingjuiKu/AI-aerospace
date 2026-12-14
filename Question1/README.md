# Question 1 · Local geometry of an ascent solution

**HippaLove Team** · AI + Aerospace · Lean 4.24.0

A large payload change separates the reference case and the submitted trajectory. Much smaller changes remain when the control layout and active constraints are held fixed. This project studies the local problem. It reconstructs the tangent space, follows the curvature of the payload on that space and checks the orbital interpretation against the measured coast.

## Run

[Reference output and proof audit](RESULTS.md)

Use the pinned [Lean toolchain](https://lean-lang.org/install/) with Lake. A standard Lean installation includes the required libraries. From the directory containing this README run

```sh
lake build
lake exe question1
lake env lean Tests.lean
```

The build checks the formal developments imported by `Ascent.lean`. The executable reads the seven local CSVs and prints its calculations. A failed check exits with an error. The final line of the main program is `PASS | Question 1`. The tests also print the logical dependencies of selected theorems. A clean build requires no additional packages, numerical libraries or online services once the compiler is installed.

## From a Jacobian to a constant-payload section

Let the scaled design vector be $z\in\mathbb{R}^{29}$, the active residuals be $F(z)\in\mathbb{R}^{15}$ and their Jacobian be $J$. A perturbation that preserves the active equations to first order satisfies $Jv=0$. A right inverse $R$ of $J$ yields the projector $P=I-RJ$. Multiplying by $J$ gives $JP=0$. For every tangent vector $v$, $Pv=v$, so the image of $P$ is exactly the kernel of $J$.

The formalization in [Geometry.lean](Ascent/Geometry.lean) works over rational coordinates. A regular frame supplies $JR=I_m$, $WZ=I_k$ and $ZW=P$. Taking traces of $ZW+RJ=I_n$ gives $k+m=n$ by cyclicity, even when the factors are rectangular. Here $k=14$. The choice of $R$ determines the complementary subspace. If its columns lie in the row space of $J$, then tangent and normal components are orthogonal.

[ExactFrame.lean](Ascent/ExactFrame.lean) independently interprets each printed Jacobian entry as a rational number. It eliminates $[J\mid I]$, builds a coordinate frame and checks all four identities $JR=I$, $JZ=0$, $WZ=I$ and $RJ+ZW=I$ by exact arithmetic. This frame is generally oblique. The spectral replay uses the separately archived orthonormal basis. Both bases describe the tangent space. Coefficients of a vector in one basis must be transformed before they can be used in the other.

Suppose the active equations are twice differentiable on one fixed event branch. Write $H_i$ for their Hessians, $B(v,w)_i=v^\mathsf{T}H_iw$ and $a$ for the ambient linear payload coefficient. Differentiating the constraint twice along a feasible curve gives

$$
J\dot z=0,\qquad J\ddot z+B(\dot z,\dot z)=0.
$$

For tangent coordinates $p,q$, the normal part of the mixed derivative is $-RB(Zp,Zq)$. Its projection against $a$ is the second derivative of the restricted linear payload in the chosen normal chart,

$$
g=Z^\mathsf{T}a,\qquad
H_M[p,q]=-\sum_i(R^\mathsf{T}a)_i\,(Zp)^\mathsf{T}H_i(Zq).
$$

A constant-payload direction satisfies $g^\mathsf{T}p=0$. When some entry of $g$ is nonzero, eliminating that coordinate gives 13 free directions. At second order, the tangent acceleration $b=-H_M[p,p]g/(g^\mathsf{T}g)$ cancels the induced payload curvature. The ambient acceleration is $Zb-RB(Zp,Zp)$. The theorem `Regular.Frame.isopayload` verifies both constraint and payload equations through second order. These are identities of local derivative coefficients. Existence of a smooth neighborhood requires regularity of the physical model.

## What the spectrum predicts

The full matrix comes from a retracted finite-difference calculation at step 0.012. A symmetric 14-dimensional stencil uses 28 axial points and 364 mixed points. [Differences.lean](Ascent/Differences.lean) proves the axial and four-corner formulas on a quadratic, derives the quartic truncation terms and bounds numerator errors when each evaluation is perturbed by at most $\epsilon$. Division by the stencil denominators gives the error bounds $\epsilon/h$ and $4\epsilon/h^2$ for the gradient and diagonal Hessian, respectively.

[Numerics.lean](Ascent/Numerics.lean) uses a cyclic Jacobi eigensolver in binary64. The chart plane contains the trial direction and the orthogonalized lowest eigenvector. The five leading modes account for 99.071% of squared curvature, 14.561% of the squared retracted gradient norm and 15.434% of the squared trial length. Thus high curvature concentration alone tells us little about where the first-order gain lies. `Spectrum.tail_bounds` quantifies the error in the directional quadratic term. The second archived step, 0.024, supplies eigenvalues only.

| Quantity | Replay target |
| --- | ---: |
| Jacobian rank and tangent dimension | 15 and 14 |
| Condition number before and after row normalization | 611.17 and 64.60 |
| Negative and positive eigenvalues at either step | 12 and 2 |
| Angle between projected and retracted gradients | 34.047° |
| Feasible chart nodes | 248 of 561 |
| Best observed gain among passing nodes | 0.095876 kg |
| RMS error over the grid, linear / five modes / full | 26.502 / 1.352 / 0.720 g |
| Trial endpoint gain with a slightly negative slack | 0.099668 kg |

The grid is nonuniform. Each sampled node has the same weight in the RMS calculation. The additional 21 line samples test the model along one step. See the [data dictionary](Data/README.md) for units, coordinate conventions and provenance.

## Physics and time alignment

The integrated speed change equals thrust magnitude integral minus steering, aerodynamic and signed gravity losses. [Physics.lean](Ascent/Physics.lean) derives the algebraic ledger and proves the polar invariants from the two-body acceleration laws. For reciprocal radius $u=1/r$, conservation of specific energy gives

$$
(v_1-v_2)(v_1+v_2)=2\mu(u_1-u_2).
$$

Eliminating the common scale from vis-viva and angular momentum gives the remaining height to apoapsis at flight-path angle $\gamma$,

$$
r_a-r=\frac{rr_p\sin^2\gamma}{r\cos^2\gamma-r_p}.
$$

The denominator must be nonzero. `height_remainder` gives the exact remainder after retaining the term linear in $\sin^2\gamma$. [Coast.lean](Ascent/Coast.lean) uses the five phase integrals and the two recorded states embedded in the module. From $a=-\mu/(2\varepsilon)$ and $e^2=1-h^2/(\mu a)$ it reconstructs the eccentric anomalies. The first sample is inbound and the second outbound. The phase difference in $M=E-e\sin E$ divided by $\sqrt{\mu/a^3}$ gives 2,540.045128 s. The event interval is 2,540.121383 s. Aligning the final epoch places the first sample at 368.400 s on the 0.1 s grid. The corresponding first-order correction accounts for the 0.002323 m/s discrepancy between the endpoint speed drop and the integral.

The reported payload rises from 8,214.70 kg to 10,664.52 kg. Those masses are recorded inputs. The local chart, speed ledger and sampled two-body coast can be replayed here. A cold-start trajectory optimizer, high-fidelity force model and a proof of global launch optimality fall outside this release.

## Verification boundaries

Lean checks the rational algebra and theorems during the build. It executes the matrix and sample checks at run time. The exact frame test concerns the decimal table, while the chart and orbit calculations compare floating-point outputs with tolerances stated in the source. The compiler does not infer measurement accuracy or smoothness from the CSVs.

Original code and documentation use the [MIT license](LICENSE).

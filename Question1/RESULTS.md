# Reference run for Question 1

HippaLove Team · Lean 4.24.0 · Apple Silicon

The main executable produced the following output. The final digits of floating-point diagnostics can vary with the platform.

## Main run

```text
HippaLove Team | Question 1 | Local geometry and orbital mechanics
Exact decimal Jacobian | rank 15 | tangent 14 | regular payload level 13
  Verified JR = I, JZ = 0, WZ = I and RJ + ZW = I over the rationals
Local ascent geometry: tangent dimension 14, |JZ|_F = 3.965973e-15
  J (original): rank 15, sigma min/max 0.666486/407.336152, condition 611.170278
  Terminal sensitivities (kg per km, m/s, degree, degree): #[-6.749552, -6.090515, 5.256258, -43.372199]
  J (unit rows): rank 15, sigma min/max 0.026056/1.683118, condition 64.597315
  h=0.012000: C5=0.990711, gap 5-6=10.772204, 12 negative, 2 positive
  h=0.024000: C5=0.990531, gap 5-6=10.847688, 12 negative, 2 positive
  |gJ|=5.329651, |gR|=3.783703, difference 3.050214, angle 34.047364 deg
  Trial angles (gJ, gR, leading eigenline): 39.995887, 22.015542, 82.850278 deg
  gJ: squared projection 0.341477, subspace angle 54.242207 deg
  gR: squared projection 0.145606, subspace angle 67.568219 deg
  step: squared projection 0.154343, subspace angle 66.867094 deg
  chart y: squared projection 0.986694, subspace angle 6.623942 deg
  Directional curvature: -10.536301, rank five: -8.492569, relative deficit 0.193971
  Leading and remaining gain (g): 9.965998, 90.526766; tail quadratic bound 6.505693 g
  Trial change from corrected base: 0.105234 + (-0.004741) = 0.100493 kg
  Including offset: 0.100284 kg predicted, 0.099668 kg observed
  21 samples: RMSE 0.212353 g, max error 0.615298 g; endpoint slack -43.682689e-9
  Chart: 561 nodes; pass / pressure only / load only / both failed: #[248, 44, 209, 60]
  Best passing node at (0.028750, -0.000224): 0.095876 kg observed
  Linear (g): RMSE all/pass/fail 26.501655/7.315760/34.877165; max on pass 30.584531
  Rank five (g): RMSE all/pass/fail 1.351936/0.499278/1.754534; max on pass 1.392677
  Full (g): RMSE all/pass/fail 0.720401/0.181587/0.950817; max on pass 0.521417
Local geometry replay: PASS
Speed ledger (m/s)
  Payload gain 2449.820000 kg (29.822392 percent)
  Reference | thrust 9418.025003 | turn 650.605850 | air 58.086763 | gravity 1469.595238
  Speed residual 0.001028 m/s | pre-coast upper-stage share 0.679810
  Submitted | thrust 8960.087726 | turn 579.345253 | air 123.198053 | gravity 1068.074700
  Speed residual 0.001146 m/s | pre-coast upper-stage share 0.989498
  Gravity reduction in phases 1 and 3 527.427998 | net 401.520538
Two-body coast
  Semimajor axis 6682.665259 km | eccentricity 0.029102 | apsis altitudes 110.049957, 499.006562 km
  E -0.110700 rad | M -0.107485 rad | radial -25.569452 m/s | transverse 7949.809620 m/s
  E 2.836774 rad | M 2.828040 rad | radial 65.632451 m/s | transverse 7511.353309 m/s
  Sample span 2540.045128 s | event span 2540.121383 s | time to apoapsis 271.310142 s
  Speed drop 438.210696 m/s | integral 438.208373 m/s | timing correction -0.002321 m/s
PASS | Question 1
```

## Tests and proof dependencies

The audit includes generated lemmas and private helpers in the formal modules. Its count includes declarations that Lean creates during elaboration.

```text
PASS | exact rank, damaged inverse, singular cases and decimal parser
'Ascent.Geometry.Regular.Frame.ascent_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Geometry.Regular.Frame.pullback_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Geometry.Regular.Frame.isopayload' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Geometry.Level.thirteen_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Geometry.Spectrum.tail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Differences.four_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Physics.polar_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ascent.Physics.height_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS | axiom audit of 166 theorem declarations including generated lemmas
```

# Reference run for Question 4

HippaLove Team · Lean 4.24.0 · Apple Silicon

The main executable produced the following output. The maximum-flow algorithm may produce a different witness when the order of equal-cost edges changes.

## Main run

```text
HippaLove Team | Question 4 | Observation scheduling
Observations 11443 | inequalities 63800 | positive multipliers 16396
Exposure 2118570 s | weight 47281 | fixed-order optimum 12008918/300
Rebuilt maximum flow 47281 in 52 level graphs
Minimal face | dimension 28 | rank 22858 | movable visits 54
Lattice points 17616068464435482964170688985825280000 | relative interior 163639568682063740649505554432000000
Optimal face | dimension 6442 | persistent 16493 | released 6472
Independent one-second moves 1937 | at least 2^1937 integer optima
Duration map | rank 6159 | kernel 283 | exposure conserved by weight
Pinned 1435 | translation only 2813 | variable duration 7195
Can move earlier 3717 | later 3955 | both 1230
Shorter only 2843 | longer only 3116 | both 1236 | full range 1545
Independent factors 1473 | largest 591 groups
Eight-visit factor | feasible 90610 of 221085 | score 10359/300
Window erosion | seconds per side, windows, eligible targets, aggregate seconds
  0, 575345, 9998, 2470960
  1, 573658, 9998, 2470810
  2, 571979, 9998, 2470660
  5, 566782, 9998, 2470210
  10, 558048, 9997, 2469460
  30, 522431, 9991, 2466460
Archived integer upper bound 12667152/300 | unused capacity 9100 s
Gap in 1/30000000 score units | capacity 3349995219 | target chains 62473486001
PASS | Question 4
```

## Tests and proof dependencies

The audit includes generated lemmas and private helpers in the formal modules. Its count includes declarations that Lean creates during elaboration.

```text
Rebuilt maximum flow 3 in 1 level graphs
PASS | flow, malformed certificates, zero cycles and shortest paths
'Observation.Proofs.certified_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Observation.Proofs.optimal_shift_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Observation.Proofs.rigidity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Observation.Proofs.duration_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Observation.Proofs.exposure_conserved' depends on axioms: [propext, Quot.sound]
'Observation.Proofs.Pricing.schedule_upper_bound' depends on axioms: [propext, Quot.sound]
'Observation.Examples.example_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Observation.Examples.slice_count' does not depend on any axioms
PASS | axiom audit of 204 theorem declarations including generated lemmas
```

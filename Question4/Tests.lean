import Lean
import Observation

open Observation

/-! A one-visit network, a zero cycle and a positive detour. -/
#eval show IO Unit from do
  let jobs : Array Visit := #[⟨3,180,0,0,-1,-1,-1,-1⟩]
  let arcs : Array Edge := #[⟨2,0,0⟩, ⟨1,2,0⟩, ⟨0,1,60⟩, ⟨1,0,60⟩]
  let prices ← Flow.solve jobs arcs
  let m : Instance := ⟨jobs,arcs,prices,720⟩
  unless validFlow m && prices == #[3,3,0,0] do throw (IO.userError "Bad toy flow")
  for bad in [#[2,3,0,0], #[3,3,1,1], #[3,3,-1,-1], #[3]] do
    if validFlow {m with prices := bad} then throw (IO.userError "Bad witness accepted")
  let p := strong #[#[1],#[0,2],#[3],#[2]]
  unless p.count == 2 && p.label[0]! == p.label[1]! && p.label[1]! < p.label[2]! do
    throw (IO.userError "Incorrect component order")
  let g := network 4 #[⟨0,1,0⟩,⟨1,0,0⟩,⟨1,2,1⟩,⟨2,3,2⟩,⟨3,0,5⟩,⟨0,3,9⟩]
  let dist ← distances g 0
  unless dist == #[0,0,1,3] && boundedDistance g 1 2 0 9 == 7 do
    throw (IO.userError "Incorrect shortest path")
  IO.println "PASS | flow, malformed certificates, zero cycles and shortest paths"

#print axioms Observation.Proofs.certified_optimal
#print axioms Observation.Proofs.optimal_shift_iff
#print axioms Observation.Proofs.rigidity_iff
#print axioms Observation.Proofs.duration_iff
#print axioms Observation.Proofs.exposure_conserved
#print axioms Observation.Proofs.Pricing.schedule_upper_bound
#print axioms Observation.Examples.example_optimal
#print axioms Observation.Examples.slice_count

/- Audit every theorem in the proof modules, including private helpers.
Reject any axiom outside the standard Lean logical foundations. -/
open Lean in
run_meta do
  let env ← getEnv
  let modules : Array Name := #[`Observation.Proofs, `Observation.Examples]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (decl,info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    unless modules.contains env.header.moduleNames[idx.toNat]! do continue
    if let .axiomInfo _ := info then throwError "Unexpected axiom {decl}"
    if let .thmInfo _ := info then
      for ax in (← collectAxioms decl) do
        unless allowed.contains ax do throwError "Unexpected dependency of {decl} on {ax}"
      count := count+1
  if count == 0 then throwError "No theorems found"
  logInfo m!"PASS | axiom audit of {count} theorem declarations including generated lemmas"

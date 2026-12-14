import Lean
import Ascent

open Ascent

/-! Minimal negative and positive tests independent of the archive. -/
#eval show IO Unit from do
  let j : ExactFrame.Matrix := #[#[1,2,0], #[0,1,3]]
  let some d := ExactFrame.decompose j | throw (IO.userError "Full rank example failed")
  unless ExactFrame.verify j d do throw (IO.userError "Invalid coordinate decomposition")
  let bad := {d with right := ExactFrame.matrix 3 2 (fun _ _ => 0)}
  if ExactFrame.verify j bad then throw (IO.userError "Accepted a broken right inverse")
  let deficient : ExactFrame.Matrix := #[#[1,2,3], #[2,4,6]]
  if (ExactFrame.decompose deficient).isSome then throw (IO.userError "Accepted duplicate rows")
  let fixed : ExactFrame.Matrix := #[#[1,0,0], #[0,1,0]]
  let some d0 := ExactFrame.decompose fixed | throw (IO.userError "Fixed-coordinate rank error")
  if ExactFrame.verify fixed d0 then throw (IO.userError "Accepted a singular payload level")
  unless ExactFrame.decimal "-0.012" == some ((-3 : Rat)/250) do
    throw (IO.userError "Incorrect decimal conversion")
  IO.println "PASS | exact rank, damaged inverse, singular cases and decimal parser"

#print axioms Ascent.Geometry.Regular.Frame.ascent_dimension
#print axioms Ascent.Geometry.Regular.Frame.pullback_second
#print axioms Ascent.Geometry.Regular.Frame.isopayload
#print axioms Ascent.Geometry.Level.thirteen_coordinates
#print axioms Ascent.Geometry.Spectrum.tail_bounds
#print axioms Ascent.Differences.four_corners
#print axioms Ascent.Physics.polar_invariants
#print axioms Ascent.Physics.height_quotient

/- Audit every theorem in the proof modules, including private helpers.
Reject any axiom outside the standard Lean logical foundations. -/
open Lean in
run_meta do
  let env ← getEnv
  let modules : Array Name := #[`Ascent.Geometry, `Ascent.Differences, `Ascent.Physics]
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

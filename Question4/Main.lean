import Observation

open Observation

def main (args : List String) : IO Unit := do
  IO.println "HippaLove Team | Question 4 | Observation scheduling"
  let m ← load
  let prices ← Flow.solve m.visits m.arcs
  let rebuilt := {m with prices := prices}
  check (validFlow rebuilt) "Rebuilt dual certificate rejected"
  let (p,q) := partitions rebuilt
  minimal rebuilt p
  optimal rebuilt q
  exposure rebuilt q
  let edges := tighten (contract rebuilt q)
  ranges rebuilt q edges
  robustness
  gapReport rebuilt
  match args with
  | [] => pure ()
  | [op,r,file] =>
    let some i := r.toNat? | throw (IO.userError "Expected a zero-based row number")
    check (op == "--minimize" || op == "--maximize") "Expected --minimize or --maximize"
    optimizeRow rebuilt q edges i (op == "--maximize") file
  | _ => throw (IO.userError "Usage: question4 [--maximize|--minimize ROW NEW_FILE.csv]")
  IO.println "PASS | Question 4"

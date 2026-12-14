import Observation.Faces

namespace Observation

/-- Keep the smallest slack of each directed component pair. -/
def tighten (edges : Array Edge) : Array Edge := Id.run do
  let mut table : Std.HashMap (Nat × Nat) Int := {}
  for e in edges do
    let key := (e.u, e.v)
    table := table.insert key (min e.slack (table.getD key e.slack))
  return table.toArray.map fun ((u,v),h) => ⟨u,v,h⟩

def verifyShift (m : Instance) (p : Partition) (delta : Array Int) : IO Unit := do
  check (delta[p.label[m.anchor]!]! == 0) "Origin moved"
  for e in m.arcs do
    check (delta[p.label[e.u]!]! - delta[p.label[e.v]!]! ≤ e.slack) "Infeasible schedule"
  let mut score := 0
  for i in [:m.visits.size] do
    let v := m.visits[i]!
    let change := delta[p.label[finish i]!]! - delta[p.label[start i]!]!
    score := score+v.w*(v.d+change+60)
  check (score == m.score) "Schedule left the optimal face"

/-- Rebuild the three-variable factor from its component IDs, then
enumerate the integer box against the full collection of crossing arcs. -/
def exampleFactor (m : Instance) (p : Partition) (edges : Array Edge)
    (lo hi : Array Int) : IO Unit := do
  let mut linked : Graph := Array.replicate p.count #[]
  let kept := edges.filter (fun e => hi[e.u]! - lo[e.v]! > e.slack)
  for e in kept do linked := connect linked e.u e.v
  let blocks := components linked
  let mut sizes := Array.replicate blocks.count 0
  for a in blocks.label do sizes := sizes.modify a (· + 1)
  check (kept.size == 6542 && blocks.count-1 == 1473 &&
    sizes.foldl max 0 == 591) "Unexpected factor decomposition"
  let keys := #[p.label[start 2037]!, p.label[start 7605]!, p.label[start 1554]!]
  let b := blocks.label[keys[0]!]!
  let mut label := Array.replicate p.count 0
  for j in [:3] do
    let i := keys[j]!
    check (blocks.label[i]! == b && sizes[b]! == 3 && label[i]! == 0 &&
      lo[i]! == 0 && hi[i]! == (if j == 1 then 84 else 50)) "Example factor changed"
    label := label.set! i (j+1)
  let rows := (Array.range m.visits.size).filter (fun i =>
    label[p.label[start i]!]! != 0 || label[p.label[finish i]!]! != 0)
  check (rows == #[1554,2037,2552,4356,4782,6479,7605,11044]) "Wrong factor membership"
  let mut cuts := #[]
  for e in edges do
    let i := label[e.u]!
    let j := label[e.v]!
    if i != j then cuts := cuts.push (Edge.mk i j e.slack)
  let mut count := 0
  let mut formula := 0
  for x in [:51] do
    formula := formula+(85-x)*(51-x)
    for y in [:85] do
      for z in [:51] do
        let delta := #[0,Int.ofNat x,Int.ofNat y,Int.ofNat z]
        let ok := cuts.all (fun e => delta[e.u]! - delta[e.v]! ≤ e.slack)
        check (ok == (decide (x ≤ y) && decide (x ≤ z))) "Three-coordinate reduction failed"
        if ok then
          count := count+1
          let mut score : Int := 0
          for i in rows do
            let v := m.visits[i]!
            let ds := delta[label[p.label[start i]!]!]!
            let de := delta[label[p.label[finish i]!]!]!
            score := score + v.w*(v.d+de-ds+60)
          check (score == 10359) "Factor score changed"
  check (count == formula && formula == 90610) "Lattice sum disagrees with enumeration"
  IO.println s!"Independent factors {blocks.count-1} | largest {sizes.foldl max 0} groups"
  IO.println s!"Eight-visit factor | feasible {count} of {51*85*51} | score 10359/300"

/-- Compute both endpoints of each duration interval separately. -/
def ranges (m : Instance) (p : Partition) (edges : Array Edge) : IO Unit := do
  let z := p.label[m.anchor]!
  let g := network p.count edges
  let lo := (← distances g z).map (fun t => -t)
  let hi ← distances (network p.count edges true) z
  verifyShift m p lo
  verifyShift m p hi
  let earlier := (lo.filter (· < 0)).size
  let later := (hi.filter (· > 0)).size
  let mut both := 0
  for j in [:p.count] do
    check ((j == z) == (lo[j]! == hi[j]!)) "Unexpected pinned group"
    if lo[j]! < 0 && hi[j]! > 0 then both := both+1
  check (earlier == 3717 && later == 3955 && both == 1230) "Displacement count mismatch"
  IO.println s!"Can move earlier {earlier} | later {later} | both {both}"
  let mut shorter := 0
  let mut longer := 0
  let mut either := 0
  let mut full := 0
  for i in [:m.visits.size] do
    let a := p.label[start i]!
    let b := p.label[finish i]!
    let d := m.visits[i]!.d
    let dec := boundedDistance g z a b (min (d-120) (hi[a]!-lo[b]!))
    let inc := boundedDistance g z b a (min (240-d) (hi[b]!-lo[a]!))
    check (d-dec ≥ 120 && d+inc ≤ 240 && (a == b) == (dec+inc == 0)) "Invalid duration interval"
    if dec > 0 && inc > 0 then either := either+1
    else if dec > 0 then shorter := shorter+1
    else if inc > 0 then longer := longer+1
    if dec+inc == 120 then full := full+1
    if i == 4782 then check (d-dec == 124 && d+inc == 212) "Example duration mismatch"
  check (shorter == 2843 && longer == 3116 && either == 1236 && full == 1545) "Duration count mismatch"
  IO.println s!"Shorter only {shorter} | longer only {longer} | both {either} | full range {full}"
  exampleFactor m p edges lo hi

/-- Optimize one row over the entire fixed-order optimal face. Every row
of the returned schedule carries a start and end shift in seconds. -/
def optimizeRow (m : Instance) (p : Partition) (edges : Array Edge)
    (i : Nat) (maximize : Bool) (file : String) : IO Unit := do
  check (i < m.visits.size) "Row index outside the observation table"
  let a := p.label[start i]!
  let b := p.label[finish i]!
  let src := if maximize then b else a
  let dst := if maximize then a else b
  let dist ← distances (network p.count edges) src
  let delta := dist.map (fun d => dist[p.label[m.anchor]!]! - d)
  verifyShift m p delta
  check (delta[src]!-delta[dst]! == dist[dst]!) "Extremal potential is inconsistent"
  let mut out := "row,start_shift_s,end_shift_s,duration_s\n"
  for j in [:m.visits.size] do
    let ds := delta[p.label[start j]!]!
    let de := delta[p.label[finish j]!]!
    out := out ++ s!"{j},{ds},{de},{m.visits[j]!.d+de-ds}\n"
  check (!(← System.FilePath.pathExists file)) "Output path already exists"
  IO.FS.writeFile file out
  IO.println s!"Row {i} reaches {m.visits[i]!.d+delta[b]!-delta[a]!} s | saved {file}"

end Observation

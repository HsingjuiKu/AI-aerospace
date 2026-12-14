import Std

/-! The input order is part of the witness format. Times are integer seconds.
An arc (u,v,h) means that the endpoint displacements satisfy y[u] - y[v] ≤ h. -/
namespace Observation

def check (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

def readTable (path header : String) : IO (Array (Array Int)) := do
  let lines := ((← IO.FS.readFile path).replace "\r\n" "\n").trim.splitOn "\n"
  check (lines.head? == some header) s!"{path}: unexpected column names"
  let width := (header.splitOn ",").length
  let mut out := #[]
  for line in lines.drop 1 do
    let mut row := #[]
    for field in line.splitOn "," do
      let some v := field.toInt? | throw (IO.userError s!"{path}: invalid integer at row {out.size}")
      row := row.push v
    check (row.size == width) s!"{path}: wrong row width at row {out.size}"
    out := out.push row
  return out

structure Visit where
  w : Int
  d : Int
  left : Int
  right : Int
  station : Int
  stationGap : Int
  target : Int
  targetGap : Int
  deriving Inhabited

structure Edge where
  u : Nat
  v : Nat
  slack : Int
  deriving Inhabited, Repr

structure Instance where
  visits : Array Visit
  arcs : Array Edge
  prices : Array Int
  score : Int
  deriving Inhabited

def start (i : Nat) := 2*i
def finish (i : Nat) := 2*i+1
def Instance.anchor (m : Instance) := 2*m.visits.size

/-- Check both successor forests against a single consistent time assignment.
Each connected component has an arbitrary origin. -/
def checkTimes (adj : Array (Array (Nat × Int))) : IO Unit := do
  let mut epoch : Array (Option Int) := Array.replicate adj.size none
  for root in [:adj.size] do
    if epoch[root]!.isSome then continue
    epoch := epoch.set! root (some 0)
    let mut todo := #[root]
    for _ in [:adj.size] do
      if todo.isEmpty then break
      let u := todo.back!
      todo := todo.pop
      for (v, dt) in adj[u]! do
        let t := epoch[u]!.get! + dt
        if let some previous := epoch[v]! then
          check (previous == t) s!"Inconsistent clocks at rows {u}, {v}"
        else
          epoch := epoch.set! v (some t)
          todo := todo.push v
    check todo.isEmpty "Clock traversal did not finish"

def build (jobs : Array Visit) : IO (Array Edge) := do
  let n := jobs.size
  let z := 2*n
  let mut arcs := #[]
  for i in [:n] do
    let a := jobs[i]!
    check ([2,3,5].contains a.w && 120 ≤ a.d && a.d ≤ 240 &&
      a.left ≥ 0 && a.right ≥ 0) s!"Invalid observation at row {i}"
    arcs := arcs.push (Edge.mk z (start i) a.left)
  for i in [:n] do arcs := arcs.push ⟨finish i, z, jobs[i]!.right⟩
  for i in [:n] do arcs := arcs.push ⟨start i, finish i, jobs[i]!.d - 120⟩
  for i in [:n] do arcs := arcs.push ⟨finish i, start i, 240 - jobs[i]!.d⟩
  let mut adj : Array (Array (Nat × Int)) := Array.replicate n #[]
  for isStation in [true, false] do
    let mut seen := Array.replicate n false
    for i in [:n] do
      let a := jobs[i]!
      let (next, gap, limit) := if isStation then (a.station, a.stationGap, 30)
        else (a.target, a.targetGap, 172800)
      if next == -1 && gap == -1 then continue
      let j := next.toNat
      check (next ≥ 0 && j < n && gap ≥ limit) s!"Invalid successor at row {i}"
      check (!seen[j]!) s!"Two predecessors at row {j}"
      seen := seen.set! j true
      arcs := arcs.push ⟨finish i, start j, gap-limit⟩
      adj := adj.modify i (·.push (j, a.d+gap))
      adj := adj.modify j (·.push (i, -(a.d+gap)))
    let chains := seen.filter (· == false)
    check (chains.size == (if isStation then 10 else 4848)) "Unexpected chain count"
  checkTimes adj
  return arcs

/-- Fail on a missing, negative, misplaced or unbalanced dual multiplier. -/
def validFlow (m : Instance) : Bool := Id.run do
  if m.prices.size != m.arcs.size then return false
  let mut net : Array Int := Array.replicate (m.anchor+1) 0
  for i in [:m.arcs.size] do
    let a := m.arcs[i]!
    let p := m.prices[i]!
    if a.u > m.anchor || a.v > m.anchor || a.slack < 0 || p < 0 || p*a.slack != 0 then
      return false
    net := net.modify a.u (· + p)
    net := net.modify a.v (· - p)
  for i in [:m.visits.size] do
    let w := m.visits[i]!.w
    if net[start i]! != -w || net[finish i]! != w then return false
  return net[m.anchor]! == 0

def load : IO Instance := do
  let raw ← readTable "Data/intervals.csv"
    "weight,duration_s,left_slack_s,right_slack_s,station_next,station_gap_s,target_next,target_gap_s"
  let jobs : Array Visit := raw.map fun r => ⟨r[0]!,r[1]!,r[2]!,r[3]!,r[4]!,r[5]!,r[6]!,r[7]!⟩
  check (jobs.size == 11443) "Observation count changed"
  let arcs ← build jobs
  let witness ← readTable "Data/flow.csv" "constraint_id,flow"
  let mut prices : Array Int := Array.replicate arcs.size 0
  for r in witness do
    let i := r[0]!.toNat
    check (r[0]! ≥ 0 && i < arcs.size && r[1]! > 0) "Flow row outside its domain"
    check (prices[i]! == 0) s!"Repeated flow at constraint {i}"
    prices := prices.set! i r[1]!
  let w := jobs.foldl (fun s a => s+a.w) 0
  let duration := jobs.foldl (fun s a => s+a.d) 0
  let units := jobs.foldl (fun s a => s+a.w*(a.d+60)) 0
  let m : Instance := ⟨jobs, arcs, prices, units⟩
  check (validFlow m) "Flow certificate rejected"
  check (arcs.size == 63800 && witness.size == 16396 && units == 12008918 &&
    w == 47281 && duration == 2118570) "Unexpected totals"
  IO.println s!"Observations {jobs.size} | inequalities {arcs.size} | positive multipliers {witness.size}"
  IO.println s!"Exposure {duration} s | weight {w} | fixed-order optimum {units}/300"
  return m

end Observation

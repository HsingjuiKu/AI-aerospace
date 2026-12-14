import Observation.Model

/-! Integer maximum flow on the tight constraint graph. Each forward arc
is stored immediately before its reverse. The implementation uses a level
graph and a stack so that a long observation chain needs no recursion. -/
namespace Observation.Flow

structure Residual where
  adj : Array (Array Nat)
  head : Array Nat
  cap : Array Int
  deriving Inhabited

def rev (i : Nat) := if i%2 == 0 then i+1 else i-1

def pushEdge (g : Residual) (u v : Nat) (c : Int) : Residual :=
  let i := g.head.size
  ⟨(g.adj.modify u (·.push i)).modify v (·.push (i+1)),
    (g.head.push v).push u, (g.cap.push c).push 0⟩

def levels (adj : Array (Array Nat)) (head : Array Nat) (cap : Array Int)
    (src : Nat) : Array Nat := Id.run do
  let mut depth := (Array.replicate adj.size adj.size).set! src 0
  let mut q := #[src]
  for k in [:adj.size] do
    if k == q.size then break
    let u := q[k]!
    let next := depth[u]!+1
    for i in adj[u]! do
      let v := head[i]!
      if cap[i]! > 0 && depth[v]! == adj.size then
        depth := depth.set! v next
        q := q.push v
  return depth

/-- A phase follows admissible arcs and restarts from the source after
each augmentation. Failed arcs advance permanently within this level graph. -/
def saturate (adj : Array (Array Nat)) (head depth : Array Nat) (initial : Array Int)
    (src dst : Nat) (limit : Int) : IO (Int × Array Int) := do
  let mut ptr := Array.replicate adj.size 0
  let mut cap := initial
  let mut sent : Int := 0
  let mut path : Array Nat := #[]
  let mut u := src
  -- Between two successful paths each backtrack consumes an adjacency entry.
  let fuel := (limit.toNat+1)*(3*head.size+adj.size+2)
  for _ in [:fuel] do
    if u == dst then
      let mut amount := limit-sent
      for i in path do amount := min amount cap[i]!
      check (amount > 0) "Zero bottleneck on a residual path"
      for i in path do
        cap := cap.modify i (· - amount)
        cap := cap.modify (rev i) (· + amount)
      sent := sent+amount
      if sent == limit then return (sent,cap)
      path := #[]
      u := src
    else if ptr[u]! == adj[u]!.size then
      if path.isEmpty then return (sent,cap)
      u := head[rev path.back!]!
      path := path.pop
      ptr := ptr.modify u (· + 1)
    else
      let i := adj[u]![ptr[u]!]!
      let v := head[i]!
      if cap[i]! > 0 && depth[v]! == depth[u]!+1 then
        path := path.push i
        u := v
      else
        ptr := ptr.modify u (· + 1)
  throw (IO.userError "Level-graph work bound exceeded")

/-- No flow data is used by the solver. Inputs are the observation weights
and the tight arcs of the submitted schedule. -/
def solve (jobs : Array Visit) (arcs : Array Edge) : IO (Array Int) := do
  let src := 2*jobs.size+1
  let dst := src+1
  let total := jobs.foldl (fun s v => s+v.w) 0
  let mut graph : Residual := ⟨Array.replicate (dst+1) #[], #[], #[]⟩
  let mut tight := #[]
  for i in [:arcs.size] do
    let a := arcs[i]!
    if a.slack == 0 then
      tight := tight.push i
      graph := pushEdge graph a.u a.v total
  for i in [:jobs.size] do
    graph := pushEdge graph src (finish i) jobs[i]!.w
    graph := pushEdge graph (start i) dst jobs[i]!.w
  let ⟨adj,head,initial⟩ := graph
  let mut cap := initial
  let mut doneFlow : Int := 0
  let mut phases := 0
  for _ in [:adj.size] do
    if doneFlow == total then break
    let depth := levels adj head cap src
    if depth[dst]! == adj.size then break
    let (sent,next) ← saturate adj head depth cap src dst (total-doneFlow)
    check (sent > 0) "Max flow stalled"
    doneFlow := doneFlow+sent
    cap := next
    phases := phases+1
  check (doneFlow == total) "Tight network could not certify the score"
  let mut prices : Array Int := Array.replicate arcs.size 0
  for i in [:tight.size] do prices := prices.set! tight[i]! cap[2*i+1]!
  IO.println s!"Rebuilt maximum flow {doneFlow} in {phases} level graphs"
  return prices

end Observation.Flow

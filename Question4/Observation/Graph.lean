import Observation.Model

/-! Finite graph algorithms for endpoint equalities and feasible ranges. -/
namespace Observation

abbrev Graph := Array (Array Nat)

structure Partition where
  label : Array Nat
  count : Nat
  deriving Inhabited

def connect (g : Graph) (u v : Nat) : Graph :=
  (g.modify u (·.push v)).modify v (·.push u)

/-- Iterative depth-first traversal. The second visit emits a vertex.
There are at most two events per vertex plus one per outgoing edge. -/
def postorder (g : Graph) : Array Nat := Id.run do
  let mut seen := Array.replicate g.size false
  let mut order := #[]
  let fuel := g.foldl (fun k a => k+a.size) (2*g.size)
  for root in [:g.size] do
    if seen[root]! then continue
    let mut stack := #[(root, false)]
    for _ in [:fuel] do
      if stack.isEmpty then break
      let (v, exiting) := stack.back!
      stack := stack.pop
      if exiting then
        order := order.push v
      else if !seen[v]! then
        seen := seen.set! v true
        stack := stack.push (v, true)
        for w in g[v]! do
          if !seen[w]! then stack := stack.push (w, false)
  return order

def flood (g : Graph) (order : Array Nat) : Partition := Id.run do
  let mut labels := Array.replicate g.size g.size
  let mut count := 0
  for root in order do
    if labels[root]! != g.size then continue
    let mut stack := #[root]
    labels := labels.set! root count
    for _ in [:g.size] do
      if stack.isEmpty then break
      let v := stack.back!
      stack := stack.pop
      for w in g[v]! do
        if labels[w]! == g.size then
          labels := labels.set! w count
          stack := stack.push w
    count := count+1
  return ⟨labels,count⟩

def components (g : Graph) := flood g (Array.range g.size)

def strong (g : Graph) : Partition := Id.run do
  let mut opposite : Graph := Array.replicate g.size #[]
  for u in [:g.size] do
    for v in g[u]! do opposite := opposite.modify v (·.push u)
  return flood opposite (postorder g).reverse

/-- The active equations describe the minimal face. For the optimal face,
add a reverse inequality only on positive-flow arcs before contraction. -/
def partitions (m : Instance) : Partition × Partition := Id.run do
  let mut active : Graph := Array.replicate (m.anchor+1) #[]
  let mut directed : Graph := Array.replicate (m.anchor+1) #[]
  for i in [:m.arcs.size] do
    let e := m.arcs[i]!
    if e.slack == 0 then
      active := connect active e.u e.v
      directed := directed.modify e.u (·.push e.v)
      if m.prices[i]! > 0 then directed := directed.modify e.v (·.push e.u)
  return (components active, strong directed)

abbrev Network := Array (Array (Nat × Int))

def network (q : Nat) (edges : Array Edge) (flip : Bool := false) : Network := Id.run do
  let mut g : Network := Array.replicate q #[]
  for e in edges do
    let (u,v) := if flip then (e.v,e.u) else (e.u,e.v)
    g := g.modify u (·.push (v,e.slack))
  return g

/-- A simple shortest path has at most q-1 edges. Early exit on convergence. -/
def distances (g : Network) (root : Nat) : IO (Array Int) := do
  let inf : Int := 1000000000000
  let mut d := (Array.replicate g.size inf).set! root 0
  for _ in [:g.size] do
    let mut changed := false
    for u in [:g.size] do
      let du := d[u]!
      for (v, cost) in g[u]! do
        if du+cost < d[v]! then
          d := d.set! v (du+cost)
          changed := true
    if !changed then break
  check (d.all (· < inf)) "Unreachable displacement group"
  for u in [:g.size] do
    for (v, cost) in g[u]! do
      check (d[v]! ≤ d[u]!+cost) "Distance relaxation failed"
  return d

/-- Search for an improvement over an existing path of length cap.
Paths through the anchor are already covered by the initial upper bound.
All lengths are nonnegative. An integer label can decrease at most cap
times, hence the finite work bound. -/
def boundedDistance (g : Network) (z src dst : Nat) (cap : Int) : Int := Id.run do
  if src == dst then return 0
  if src == z || dst == z || cap == 0 then return cap
  let mut d := (Array.replicate g.size cap).set! src 0
  let mut todo := #[src]
  let mut k := 0
  for _ in [:g.size * cap.toNat + 1] do
    if k == todo.size then break
    let u := todo[k]!
    k := k+1
    let du := d[u]!
    if du ≥ d[dst]! then continue
    for (v,h) in g[u]! do
      if v != z && du+h < d[v]! then
        d := d.set! v (du+h)
        if v != dst then todo := todo.push v
  return d[dst]!

end Observation

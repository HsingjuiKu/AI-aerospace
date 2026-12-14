import Observation.Graph

/-! Exact integer lattice counts and an explicit relative-interior witness. -/
namespace Observation

def contract (m : Instance) (p : Partition) : Array Edge := Id.run do
  let mut out := #[]
  for e in m.arcs do
    let a := p.label[e.u]!
    let b := p.label[e.v]!
    if a != b then out := out.push (Edge.mk a b e.slack)
  return out

/-- In this instance free variables in the minimal face occur singly or
in disjoint pairs. Test the factorization before multiplying counts. -/
def latticeCount (edges : Array Edge) (k z : Nat) (strict : Int) : IO Nat := do
  let inf : Int := 1000000000000
  let mut lo := Array.replicate k (-inf)
  let mut hi := Array.replicate k inf
  let mut paired := Array.replicate k false
  let mut pairs := #[]
  for e in edges do
    let h := e.slack-strict
    check (h ≥ 0) "An inter-component arc should be slack"
    if e.u == z then
      lo := lo.modify e.v (max (-h))
    else if e.v == z then
      hi := hi.modify e.u (min h)
    else
      check (!paired[e.u]! && !paired[e.v]!) "Pair factors overlap"
      paired := (paired.set! e.u true).set! e.v true
      pairs := pairs.push (Edge.mk e.u e.v h)
  let mut count := 1
  for i in [:k] do
    if i == z then continue
    check (lo[i]! > -inf && hi[i]! < inf && lo[i]! ≤ hi[i]!) "Missing finite interval"
    if !paired[i]! then count := count * (hi[i]!-lo[i]!+1).toNat
  check (pairs.size == 3) "Unexpected number of pairs"
  for e in pairs do
    let mut choices := 0
    for j in [:(hi[e.u]! - lo[e.u]! + 1).toNat] do
      let x := lo[e.u]! + Int.ofNat j
      let lower := max lo[e.v]! (x-e.slack)
      choices := choices + (hi[e.v]!-lower+1).toNat
    count := count*choices
  return count

def minimal (m : Instance) (p : Partition) : IO Unit := do
  let z := p.label[m.anchor]!
  let mut movable := 0
  for i in [:m.visits.size] do
    check (p.label[start i]! == p.label[finish i]!) "A minimal-face duration varies"
    if p.label[start i]! != z then movable := movable + 1
  let edges := contract m p
  let total ← latticeCount edges p.count z 0
  let inside ← latticeCount edges p.count z 1
  check (p.count == 29 && movable == 54 && total == 17616068464435482964170688985825280000
    && inside == 163639568682063740649505554432000000) "Minimal-face count mismatch"
  IO.println s!"Minimal face | dimension {p.count-1} | rank {m.anchor+1-p.count} | movable visits {movable}"
  IO.println s!"Lattice points {total} | relative interior {inside}"

/-- The component labels from Kosaraju's second pass are a topological order.
A rank difference divided by the component count strictly relaxes every
nonpersistent inequality. Test with scaled integers to keep equality exact. -/
def optimal (m : Instance) (p : Partition) : IO Unit := do
  check (p.count == 6443 && p.label.all (· < p.count)) "Unexpected optimal partition"
  let z := p.label[m.anchor]!
  let mut leaf := (Array.replicate p.count true).set! z false
  let mut persistent := 0
  let mut cross := 0
  for i in [:m.arcs.size] do
    let e := m.arcs[i]!
    let a := p.label[e.u]!
    let b := p.label[e.v]!
    let scaled := Int.ofNat p.count*e.slack + Int.ofNat b - Int.ofNat a
    if e.slack == 0 && a == b then
      check (scaled == 0) "Persistent edge has nonzero displacement"
      persistent := persistent + 1
    else
      check (scaled > 0 && m.prices[i]! == 0) "Bad relative-interior witness"
      if e.slack == 0 then
        leaf := leaf.set! a false
        cross := cross+1
  for e in m.arcs do
    let a := p.label[e.u]!
    let b := p.label[e.v]!
    if a != b && leaf[a]! then check (e.slack ≥ 1) "Unit shift violates a constraint"
  let k := (leaf.filter id).size
  check (persistent == 16493 && cross == 6472 && k == 1937) "Active-set mismatch"
  IO.println s!"Optimal face | dimension {p.count-1} | persistent {persistent} | released {cross}"
  IO.println s!"Independent one-second moves {k} | at least 2^{k} integer optima"

/-- Each weight class has zero net exposure coefficient at every group.
The kernel translates one scalar per connected component of the visit graph. -/
def exposure (m : Instance) (p : Partition) : IO Unit := do
  let mut g : Graph := Array.replicate p.count #[]
  let mut net : Array Int := Array.replicate (6*p.count) 0
  let mut fixed := 0
  let mut rigid := 0
  let mut flexible := 0
  for i in [:m.visits.size] do
    let a := p.label[start i]!
    let b := p.label[finish i]!
    let offset := m.visits[i]!.w.toNat * p.count
    net := net.modify (offset+a) (· - 1)
    net := net.modify (offset+b) (· + 1)
    g := connect g a b
    if a != b then flexible := flexible+1
    else if a == p.label[m.anchor]! then fixed := fixed+1
    else rigid := rigid+1
  let c := (components g).count
  check (net.all (· == 0)) "Exposure is not conserved within each weight class"
  check (c == 284 && fixed == 1435 && rigid == 2813 && flexible == 7195) "Duration map mismatch"
  IO.println s!"Duration map | rank {p.count-c} | kernel {c-1} | exposure conserved by weight"
  IO.println s!"Pinned {fixed} | translation only {rigid} | variable duration {flexible}"

end Observation

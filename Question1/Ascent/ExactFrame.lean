import Std

/-! Exact rational rank test for the decimal table. This test deliberately
chooses a coordinate complement, which generally gives an oblique projector.
The numerical Hessian is expressed in a different, orthonormal basis. -/
namespace Ascent.ExactFrame

abbrev Matrix := Array (Array Rat)

def decimal (s : String) : Option Rat := do
  let negative := s.startsWith "-"
  let t := if negative then s.drop 1 else s
  let (digits,places) ← match t.splitOn "." with
    | [a,b] => some (a++b,b.length)
    | [a] => some (a,0)
    | _ => none
  let n ← digits.toNat?
  let q := (n : Rat) / ((10^places : Nat) : Rat)
  return if negative then -q else q

def jacobian : IO Matrix := do
  let raw ← IO.FS.readFile "Data/jacobian.csv"
  let mut j := #[]
  for line in ((raw.replace "\r\n" "\n").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let mut row := #[]
    for word in line.splitOn "," do
      let some x := decimal word | throw (IO.userError "Invalid rational coordinate")
      row := row.push x
    unless row.size == 29 do throw (IO.userError "Expected 29 columns")
    j := j.push row
  unless j.size == 15 do throw (IO.userError "Expected 15 constraints")
  return j

def matrix (m n : Nat) (entry : Nat → Nat → Rat) : Matrix :=
  (Array.range m).map fun i => (Array.range n).map fun j => entry i j

def unitEntry (i j : Nat) : Rat := if i == j then 1 else 0

def product (a b : Matrix) : Matrix :=
  matrix a.size b[0]!.size fun i j => Id.run do
    let mut t : Rat := 0
    for k in [:b.size] do t := t+a[i]![k]!*b[k]![j]!
    return t

structure Decomposition where
  right : Matrix
  tangent : Matrix
  coordinates : Matrix
  pivots : Array Nat

/-- Eliminate [J | I]. The pivot rows of R contain the transformed I.
The free rows of Z form I. The pivot rows of Z cancel the free columns.
W simply selects the free coordinates. -/
def decompose (j : Matrix) : Option Decomposition := Id.run do
  if j.isEmpty then return none
  let m := j.size
  let n := j[0]!.size
  if m ≥ n || j.any (fun row => row.size != n) then return none
  let mut a := matrix m (n+m) (fun i c =>
    if c < n then j[i]![c]! else unitEntry i (c-n))
  let mut pivots := #[]
  let mut free := #[]
  for c in [:n] do
    let r := pivots.size
    let mut k := r
    for i in [r:m] do
      if a[i]![c]! != 0 then
        k := i
        break
    if k == m || a[k]![c]! == 0 then
      free := free.push c
      continue
    pivots := pivots.push c
    let denom := a[k]![c]!
    let row := a[k]!.map (fun x => x/denom)
    a := (a.set! k a[r]!).set! r row
    for i in [:m] do
      if i == r then continue
      let t := a[i]![c]!
      if t == 0 then continue
      let old := a[i]!
      let reduced := (Array.range (n+m)).map (fun b => old[b]!-t*row[b]!)
      a := a.set! i reduced
  if pivots.size != m then return none
  let mut right := matrix n m (fun _ _ => 0)
  let mut tangent := matrix n free.size (fun _ _ => 0)
  for i in [:m] do
    right := right.set! pivots[i]! (a[i]!.extract n (n+m))
    tangent := tangent.set! pivots[i]! (free.map (fun c => -a[i]![c]!))
  for i in [:free.size] do
    tangent := tangent.set! free[i]! ((Array.range free.size).map (unitEntry i))
  let coordinates := matrix free.size n (fun i c => unitEntry free[i]! c)
  return some ⟨right,tangent,coordinates,pivots⟩

/-- Check matrix identities entry by entry without trusting the choice of
pivot or a floating-point tolerance. The last check tests regularity of
the payload coordinate restricted to the computed kernel. -/
def verify (j : Matrix) (d : Decomposition) : Bool := Id.run do
  let m := j.size
  let n := j[0]!.size
  let k := n-m
  if product j d.right != matrix m m unitEntry then return false
  if product j d.tangent != matrix m k (fun _ _ => 0) then return false
  if product d.coordinates d.tangent != matrix k k unitEntry then return false
  let rj := product d.right j
  let zw := product d.tangent d.coordinates
  if matrix n n (fun i c => rj[i]![c]!+zw[i]![c]!) != matrix n n unitEntry then return false
  return d.tangent[0]!.any (· != 0)

def run : IO Unit := do
  let j ← jacobian
  let some d := decompose j | throw (IO.userError "The decimal Jacobian lost row rank")
  unless verify j d do throw (IO.userError "Rational frame verification failed")
  let k := d.coordinates.size
  IO.println s!"Exact decimal Jacobian | rank {d.pivots.size} | tangent {k} | regular payload level {k-1}"
  IO.println "  Verified JR = I, JZ = 0, WZ = I and RJ + ZW = I over the rationals"

end Ascent.ExactFrame

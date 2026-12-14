import Std

/-!
Numerical replay of the archived 29-variable local model. The only inputs are
the CSVs in Data/. All calculations use binary64, including the eigensolver.
Tolerances below compare independent calculations with the archived experiment.
-/

namespace Ascent
namespace Replay

abbrev Vec := Array Float
abbrev Mat := Array Vec

private def check (ok : Bool) (what : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"Ascent replay failed: {what}"

private def near (name : String) (actual expected tolerance : Float) : IO Unit :=
  check ((actual - expected).abs <= tolerance)
    s!"{name}, got {actual}, expected {expected} within {tolerance}"

/-- The CSVs contain signed decimal numbers without exponents. -/
private def decimal (s : String) : Option Float := do
  let neg := s.startsWith "-"
  let body := if neg then s.drop 1 else s
  let (digits, places) ← match body.splitOn "." with
    | [a, b] => some (a ++ b, b.length)
    | [a] => some (a, 0)
    | _ => none
  let n ← digits.toNat?
  let x : Float := OfScientific.ofScientific n true places
  return if neg then -x else x

/-- FNV-1a on LF-normalized text catches edits even to nonbinding slacks. -/
private def load (stem : String) (rows cols : Nat) (fingerprint : UInt64) : IO Mat := do
  let path := "Data/" ++ stem ++ ".csv"
  let raw := (← IO.FS.readFile path).replace "\r\n" "\n"
  let mut hash : UInt64 := 14695981039346656037
  for b in raw.toUTF8 do
    hash := (hash ^^^ b.toUInt64) * 1099511628211
  check (hash == fingerprint) s!"{path}: data differs from the reference export"
  let mut result : Mat := #[]
  for line in (raw.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let mut row : Vec := #[]
    for token in line.splitOn "," do
      let some x := decimal token | throw <| IO.userError s!"{path}: invalid number {token}"
      row := row.push x
    check (row.size == cols) s!"{path}: wrong column count"
    result := result.push row
  check (result.size == rows) s!"{path}: wrong row count"
  return result

private def indices (n : Nat) := Array.range n
private def col (a : Mat) (j : Nat) : Vec := a.map (fun r => r[j]!)
private def tr (a : Mat) : Mat := (indices a[0]!.size).map (col a)
private def eye (n : Nat) : Mat :=
  (indices n).map fun i => (indices n).map fun j => if i == j then 1 else 0

private def dot (x y : Vec) : Float := Id.run do
  let mut acc := 0.0
  for i in [:x.size] do acc := acc + x[i]! * y[i]!
  return acc

private def norm (x : Vec) : Float := (dot x x).sqrt
private def mul (s : Float) (x : Vec) : Vec := x.map (s * ·)
private def unit (x : Vec) : Vec := mul (1 / norm x) x
private def blend (s : Float) (x : Vec) (t : Float) (y : Vec) : Vec :=
  (indices x.size).map fun i => s * x[i]! + t * y[i]!
private def diff (x y : Vec) := blend 1 x (-1) y
private def mv (a : Mat) (x : Vec) : Vec := a.map (dot x)
private def mm (a b : Mat) : Mat :=
  let bt := tr b
  a.map fun r => mv bt r
private def fro (a : Mat) : Float :=
  (a.foldl (fun s r => s + dot r r) 0.0).sqrt
private def minus (a b : Mat) : Mat :=
  (indices a.size).map fun i => diff a[i]! b[i]!
private def degrees (x : Float) : Float :=
  (min 1.0 (max (-1.0) x)).acos * (180 / 3.141592653589793)
private def angle (a b : Vec) := degrees (dot (unit a) (unit b))

/-- Rotate rows i and j by G = [[c,-s],[s,c]]. -/
private def rotate (a : Mat) (i j : Nat) (c s : Float) : Mat :=
  let x := a[i]!
  let y := a[j]!
  (a.set! i (blend c x (-s) y)).set! j (blend s x c y)

/-- Cyclic Jacobi diagonalization. Each sweep replaces A by G A G^T
and V by G V, so rows of V become orthonormal eigenvectors. -/
private def eigen (input : Mat) : IO (Vec × Mat) := do
  let n := input.size
  let mut a := input
  let mut v := eye n
  check (fro (minus input (tr input)) < 1.0e-10) "asymmetric matrix"
  for _ in [:50] do
    let mut changed := false
    for i in [:n] do
      for j in [i+1:n] do
        let b := a[i]![j]!
        if b.abs < 1.0e-13 then continue
        let tau := (a[j]![j]! - a[i]![i]!) / (2 * b)
        let sign : Float := if tau < 0 then -1 else 1
        let t := sign / (tau.abs + (1 + tau * tau).sqrt)
        let c := 1 / (1 + t*t).sqrt
        a := tr (rotate (tr (rotate a i j c (t*c))) i j c (t*c))
        v := rotate v i j c (t*c)
        changed := true
    if !changed then break
  let values := (indices n).map fun i => a[i]![i]!
  let order := (indices n).qsort (fun i j => values[i]! < values[j]!)
  let residual := (indices n).map fun i =>
    diff (mv input v[i]!) (mul values[i]! v[i]!)
  check (fro residual < 1.0e-8) "Jacobi eigenpair residual"
  check (fro (minus (mm v (tr v)) (eye n)) < 1.0e-11) "Jacobi orthogonality"
  return (order.map (fun i => values[i]!), order.map (fun i => v[i]!))

/-- Singular values from JJ^T for this small full-row-rank archive.
The rotated rows U^T J also yield an independent null-space projector
and least-squares multipliers for df = -e_0. -/
private def rankAudit (j z : Mat) (scaled : Bool) : IO Unit := do
  let a := if scaled then j.map unit else j
  let (w, u) ← eigen (mm a (tr a))
  let sv := w.map Float.sqrt
  let lo := sv[0]!
  let hi := sv.back!
  let rank := (sv.filter (· > hi * 1.0e-8)).size
  check (rank == 15) "Jacobian rank"
  let rows := mm u a
  let basis := rows.map unit
  let projector := minus (eye 29) (mm (tr basis) basis)
  let gap := fro (minus (mm z (tr z)) projector)
  check (gap < 1.0e-9) "row space and tangent space do not complement each other"
  let label := if scaled then "unit rows" else "original"
  near "condition number" (hi/lo) (if scaled then 64.5973147 else 611.1702783) 1.0e-5
  IO.println s!"  J ({label}): rank {rank}, sigma min/max {lo}/{hi}, condition {hi/lo}"
  if !scaled then
    let df := mul (-1) (eye 29)[0]!
    let coeff := (indices 15).map fun i => dot rows[i]! df / w[i]!
    let nu := mv (tr u) coeff
    let residual := norm (diff df (mv (tr j) nu))
    near "projected gradient" residual 0.00532965134 1.0e-9
    let widths : Vec := #[10, 50, 0.5, 0.5]
    let sensitivities := (indices 4).map fun i => -1000.0 * nu[i]! / widths[i]!
    let expected : Vec := #[-6.74955, -6.09051, 5.25626, -43.37220]
    check (norm (diff sensitivities expected) < 1.0e-5) "terminal sensitivities"
    IO.println s!"  Terminal sensitivities (kg per km, m/s, degree, degree): {sensitivities}"

private def spectrum (w : Vec) (h expected : Float) : IO Unit := do
  for i in [1:w.size] do check (w[i-1]! <= w[i]!) "unsorted spectrum"
  check ((w.filter (· < 0)).size == 12 && (w.filter (· > 0)).size == 2) "inertia"
  check (w[4]!.abs > max w[5]!.abs w.back!.abs) "dominant eigenvalue order"
  let first := w.extract 0 5
  let c5 := dot first first / dot w w
  near "curvature fraction C5" c5 expected 1.0e-9
  IO.println s!"  h={h}: C5={c5}, gap 5-6={w[5]! - w[4]!}, 12 negative, 2 positive"

private def projection (p : Mat) (x : Vec) (label : String) (expected : Float) : IO Unit := do
  let y := mv p x
  let fraction := dot y y / dot x x
  near label fraction expected 1.0e-8
  IO.println s!"  {label}: squared projection {fraction}, subspace angle {degrees fraction.sqrt} deg"

private def quad (h : Mat) (x : Vec) := dot x (mv h x) / 2

private def trialAudit (offset linear quadratic : Float) : IO Unit := do
  let trial ← load "trial" 21 4 0x9b31db0f5e531530
  let mut errors : Vec := #[]
  let mut peak := 0.0
  for i in [:trial.size] do
    let r := trial[i]!
    let t := r[0]!
    near "sample fraction" t (i.toFloat / 20) 1.0e-12
    let error := 1000.0 * (r[1]! - (offset + t * linear + t*t * quadratic))
    errors := errors.push error
    peak := max peak error.abs
    check (r[3]! >= 0 && r[3]! < 1.0e-7) "trial active residual"
    check ((r[2]! >= 0) == (i < 20)) "trial slack sign"
  let rmse := norm errors / (21.0 : Float).sqrt
  near "trial maximum error (g)" peak 0.615298 1.0e-6
  near "trial RMSE (g)" rmse 0.212353 1.0e-6
  near "trial measured gain (kg)" trial.back![1]! 0.099668232 1.0e-9
  IO.println s!"  Trial change from corrected base: {linear} + ({quadratic}) = {linear + quadratic} kg"
  IO.println s!"  Including offset: {offset+linear+quadratic} kg predicted, {trial.back![1]!} kg observed"
  IO.println s!"  21 samples: RMSE {rmse} g, max error {peak} g; endpoint slack {trial.back![2]! * 1.0e9}e-9"

/-- An orthonormal two-dimensional restriction of the retracted model.
The same linear term is retained in all three curvature approximations. -/
private structure Chart where
  offset : Float
  g : Vec
  h : Mat
  h5 : Mat

private def recoverChart (z h : Mat) : IO Chart := do
  let base ← load "base" 29 3 0xcc521dab5620e3a2
  let vectors ← load "directions" 14 3 0x4e006b80fde3a6f5
  let correction := diff (col base 2) (col base 1)
  let scale := base[0]![0]!
  let offset := scale * correction[0]!
  near "base offset" offset (-0.00020923355) 1.0e-10
  near "base displacement" (norm correction) 0.0000157231313 1.0e-12
  check (norm (mv (tr z) correction) < 1.0e-12) "base correction is not normal"
  let gJ := mul scale z[0]!
  let gR := col vectors 0
  let step := col vectors 1
  let u := unit step
  let (w, q) ← eigen h
  spectrum w 0.012 0.990711271
  -- The second step size has only archived eigenvalues.
  spectrum (col vectors 2) 0.024 0.990531475
  let lead := q.extract 0 5
  let p := mm (tr lead) lead
  let h5 := mm p (mm h p)
  let v0 := unit (diff q[0]! (mul (dot q[0]! u) u))
  -- The archived y axis has positive phi_g, row 12 of Z.
  let v := if dot z[12]! v0 < 0 then mul (-1) v0 else v0
  let axes := #[u, v]
  check (fro (minus (mm axes (tr axes)) (eye 2)) < 1.0e-11) "chart axes"
  near "trial length" (norm step) 0.03 1.0e-9
  near "projected gradient norm" (norm gJ) 5.3296513 1.0e-7
  near "retracted gradient norm" (norm gR) 3.7837026 1.0e-7
  near "gradient difference" (norm (diff gJ gR)) 3.0502142 1.0e-7
  near "gradient angle" (angle gJ gR) 34.0473645 1.0e-6
  IO.println s!"  |gJ|={norm gJ}, |gR|={norm gR}, difference {norm (diff gJ gR)}, angle {angle gJ gR} deg"
  IO.println s!"  Trial angles (gJ, gR, leading eigenline): {angle u gJ}, {angle u gR}, {degrees (dot u q[0]!).abs} deg"
  projection p gJ "gJ" 0.34147667
  projection p gR "gR" 0.145605705
  projection p u "step" 0.154343162
  projection p v "chart y" 0.986693860
  let k := 2 * quad h u
  let k5 := 2 * quad h5 u
  near "curvature deficit" (1 - k5/k) 0.193970539 1.0e-8
  IO.println s!"  Directional curvature: {k}, rank five: {k5}, relative deficit {1-k5/k}"
  let linear := dot gR step
  let quadratic := quad h step
  let leading := mv p step
  let trailing := diff step leading
  let first := dot gR leading + quad h leading
  let last := dot gR trailing + quad h trailing
  let bound := w[5]!.abs * dot trailing trailing / 2
  near "gain decomposition" (first + last) (linear + quadratic) 1.0e-11
  near "model gain" (linear + quadratic) 0.100492764 1.0e-9
  check ((quad h trailing).abs <= bound) "discarded quadratic term exceeds the spectral bound"
  IO.println s!"  Leading and remaining gain (g): {1000.0 *first}, {1000.0 *last}; tail quadratic bound {1000.0 *bound} g"
  trialAudit offset linear quadratic
  let restrict := fun a => mm axes (mm a (tr axes))
  return ⟨offset, mv axes gR, restrict h, restrict h5⟩

private def rmse (err : Vec) : Float := norm err / err.size.toFloat.sqrt

private def reportErrors (name : String) (errors : Vec) (passes : Array Bool)
    (expected : Vec) : IO Unit := do
  let idx := indices errors.size
  let good := (idx.filter (fun i => passes[i]!)).map (fun i => errors[i]!)
  let bad := (idx.filter (fun i => !passes[i]!)).map (fun i => errors[i]!)
  let stats := #[rmse errors, rmse good, rmse bad, good.foldl (fun a x => max a x.abs) 0.0]
  check (norm (diff stats expected) < 1.0e-6) s!"{name}: unexpected chart errors {stats}"
  IO.println s!"  {name} (g): RMSE all/pass/fail {stats[0]!}/{stats[1]!}/{stats[2]!}; max on pass {stats[3]!}"

private def chartAudit (model : Chart) : IO Unit := do
  let rows ← load "chart" 561 9 0xff825f08d0953064
  let mut counts := #[0, 0, 0, 0]
  let mut columns := Array.replicate 17 0
  let mut passes := #[]
  let mut linear : Vec := #[]
  let mut reduced : Vec := #[]
  let mut full : Vec := #[]
  let mut best := 0
  let mut fitted := 0
  let mut maxResidual := 0.0
  for i in [:rows.size] do
    let r := rows[i]!
    let j := i % 17
    check (r[0]! == rows[j]![0]! && r[1]! == rows[i-j]![1]!) "chart product grid"
    check (r[6]! >= 0 && r[7]! >= 0) "additional chart constraint active"
    maxResidual := max maxResidual r[8]!.abs
    let category := (if r[4]! < 0 then 1 else 0) + (if r[5]! < 0 then 2 else 0)
    counts := counts.set! category (counts[category]! + 1)
    passes := passes.push (category == 0)
    let xy := #[r[0]!, r[1]!]
    let first := model.offset + dot model.g xy
    let pred := first + quad model.h xy
    near s!"full chart model at point {i}" pred r[3]! 1.0e-10
    linear := linear.push (1000.0 * (first - r[2]!))
    reduced := reduced.push (1000.0 * (first + quad model.h5 xy - r[2]!))
    full := full.push (1000.0 * (pred - r[2]!))
    if category == 0 then
      columns := columns.set! j (columns[j]! + 1)
      if !passes[best]! || r[2]! > rows[best]![2]! then best := i
      if !passes[fitted]! || pred > rows[fitted]![3]! then fitted := i
  check (counts == #[248, 44, 209, 60]) "chart feasibility partition"
  check (columns == #[19,19,19,19,19,19,19,18,18,18,18,17,17,9,0,0,0]) "feasible samples by column"
  check (maxResidual < 1.52e-5) "active constraint residual"
  check (best == fitted) "measured and predicted maxima disagree"
  near "best feasible sample" rows[best]![2]! 0.095875980 1.0e-9
  near "maximum chart error" (full.foldl (fun a x => max a x.abs) 0.0) 2.609855 1.0e-6
  IO.println s!"  Chart: {rows.size} nodes; pass / pressure only / load only / both failed: {counts}"
  IO.println s!"  Best passing node at ({rows[best]![0]!}, {rows[best]![1]!}): {rows[best]![2]!} kg observed"
  reportErrors "Linear" linear passes #[26.5016548, 7.3157597, 34.8771651, 30.5845309]
  reportErrors "Rank five" reduced passes #[1.3519362, 0.4992785, 1.7545342, 1.3926774]
  reportErrors "Full" full passes #[0.7204007, 0.1815872, 0.9508172, 0.5214174]

def run : IO Unit := do
  let j ← load "jacobian" 15 29 0x0f3f1a4b351058ae
  let z ← load "tangent" 29 14 0x02b2bffcb43ad304
  let h ← load "hessian" 14 14 0x01f27553d4e3b0f7
  let residual := fro (mm j z)
  check (residual < 1.0e-10) "JZ residual"
  check (fro (minus (mm (tr z) z) (eye 14)) < 1.0e-10) "tangent basis not orthonormal"
  IO.println s!"Local ascent geometry: tangent dimension {z[0]!.size}, |JZ|_F = {residual * 1.0e15}e-15"
  rankAudit j z false
  rankAudit j z true
  chartAudit (← recoverChart z h)
  IO.println "Local geometry replay: PASS"

end Replay

/-- Read the frozen numerical inputs from the Question1 working directory. -/
def runNumerics : IO Unit := Replay.run

end Ascent

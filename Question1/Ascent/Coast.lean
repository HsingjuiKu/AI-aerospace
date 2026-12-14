import Std

/-! SI units throughout. The four columns in each phase are the integrated
thrust acceleration, steering loss, air loss and signed gravity loss.
Tiny quadrature contributions below 1e-12 m/s are rounded to zero. -/
namespace Ascent.Coast

structure Phase where
  thrust : Float
  turn : Float
  air : Float
  grav : Float
  deriving Inhabited

def reference : Array Phase := #[
  ⟨4133.405360631644, 640.6593068586468, 58.086762732433684, 703.338083476787⟩,
  ⟨0, 0, 0, 40.85094353084104⟩,
  ⟨3592.5351927040765, 7.147449863165545, 0, 433.3652036836796⟩,
  ⟨0, 0, 0, 292.85277711515744⟩,
  ⟨1692.084449179823, 2.79909294717747, 0, -0.8117699218575471⟩]

def submitted : Array Phase := #[
  ⟨4084.182303599028, 567.2769000869358, 121.84064426888492, 498.24531492026284⟩,
  ⟨0, 0, 0.743947348828958, 20.525421883178584⟩,
  ⟨4824.699389279221, 11.987990234383934, 0.6134614715805554, 111.02997455709402⟩,
  ⟨0, 0, 0, 438.20837303514907⟩,
  ⟨51.20603274250165, 0.08036241012556636, 0, 0.06561536817219363⟩]

structure Sample where
  radius : Float
  speed : Float
  momentum : Float

def first : Sample := ⟨6489377.351101043, 7949.850740293357, 51589314494.34167⟩
def last : Sample := ⟨6868178.392075016, 7511.640044368881, 51589314494.341606⟩
def mu : Float := 398600441800000.0
def earth : Float := 6378137.0

def close (tag : String) (x goal tol : Float) : IO Unit := do
  unless (x-goal).abs ≤ tol do
    throw (IO.userError s!"{tag}: computed {x}, expected {goal}, tolerance {tol}")

def ledger (tag : String) (rows : Array Phase) (target : Float) : IO Float := do
  let total := rows.foldl (fun (p : Phase) x =>
    Phase.mk (p.thrust+x.thrust) (p.turn+x.turn) (p.air+x.air) (p.grav+x.grav))
    (Phase.mk 0 0 0 0)
  let predicted := 373.23150064272534 + total.thrust - total.turn - total.air - total.grav
  let share := rows[2]!.thrust/(rows[2]!.thrust+rows[4]!.thrust)
  close tag predicted target 0.005
  IO.println s!"  {tag} | thrust {total.thrust} | turn {total.turn} | air {total.air} | gravity {total.grav}"
  IO.println s!"  Speed residual {predicted-target} m/s | pre-coast upper-stage share {share}"
  return total.grav

def energy (s : Sample) := s.speed*s.speed/2 - mu/s.radius

/-- The sign is determined by the radial branch recorded at each sample.
Check two independent formulas for the radial velocity. -/
def epoch (s : Sample) (sign a e n : Float) : IO (Float × Float) := do
  let c := (1-s.radius/a)/e
  unless c.abs ≤ 1 do throw (IO.userError "Eccentric anomaly outside its domain")
  let E := sign * c.acos
  let M := E-e*E.sin
  let vt := s.momentum/s.radius
  let vr := sign*(s.speed*s.speed-vt*vt).sqrt
  close "radial velocity" vr ((mu*a).sqrt/s.radius*e*E.sin) 0.000001
  let c2 := (vt/s.speed)*(vt/s.speed)
  let rp := a*(1-e)
  let ra := a*(1+e)
  close "remaining height" (ra-s.radius) (s.radius*rp*(1-c2)/(s.radius*c2-rp)) 0.001
  IO.println s!"  E {E} rad | M {M} rad | radial {vr} m/s | transverse {vt} m/s"
  return (M/n,vr)

def run : IO Unit := do
  IO.println "Speed ledger (m/s)"
  let gain := (10664.52-8214.70 : Float)
  IO.println s!"  Payload gain {gain} kg ({100*gain/8214.70} percent)"
  let g₀ ← ledger "Reference" reference 7612.967625073416
  let g₁ ← ledger "Submitted" submitted 7562.700074709316
  let powered := reference[0]!.grav + reference[2]!.grav - submitted[0]!.grav - submitted[2]!.grav
  close "phases one and three" powered 527.427998 0.000001
  close "net gravity change" (g₀-g₁) 401.520538 0.000001
  IO.println s!"  Gravity reduction in phases 1 and 3 {powered} | net {g₀-g₁}"
  IO.println "Two-body coast"
  close "specific energy" (energy last) (energy first) 0.0001
  close "angular momentum" last.momentum first.momentum 0.001
  let a := -mu/(2*energy first)
  let e := (1-first.momentum*first.momentum/(mu*a)).sqrt
  let n := (mu/(a*a*a)).sqrt
  let hp := (a*(1-e)-earth)/1000
  let ha := (a*(1+e)-earth)/1000
  close "periapsis altitude" hp 110.04996 0.00001
  close "apoapsis altitude" ha 499.00656 0.00001
  IO.println s!"  Semimajor axis {a/1000} km | eccentricity {e} | apsis altitudes {hp}, {ha} km"
  let (t₀,vr) ← epoch first (-1) a e n
  let (t₁,_) ← epoch last 1 a e n
  let drop := first.speed-last.speed
  let potential := 2*mu*(1/first.radius-1/last.radius)/(first.speed+last.speed)
  let integral := submitted[3]!.grav
  close "speed drop from energy" drop potential 0.0000001
  close "coast ledger discrepancy" (drop-integral) 0.00232289 0.0000001
  let beginEvent : Float := 368.323744
  let endEvent : Float := 2908.445127
  let grid := (10*beginEvent).ceil/10
  let elapsed := t₁-t₀
  let left := (3.141592653589793 : Float)/n-t₁
  let correction := (grid-beginEvent)*mu/(first.radius*first.radius)*vr/first.speed
  close "sample interval" elapsed 2540.0451284 0.00001
  close "end-aligned first sample" (endEvent-elapsed) grid 0.0001
  close "time to apoapsis" left 271.3101424 0.00001
  close "first-order timing correction" (drop+correction) integral 0.00001
  IO.println s!"  Sample span {elapsed} s | event span {endEvent-beginEvent} s | time to apoapsis {left} s"
  IO.println s!"  Speed drop {drop} m/s | integral {integral} m/s | timing correction {correction} m/s"

end Ascent.Coast

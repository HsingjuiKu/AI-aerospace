import Observation.Model

/-! Anonymous aggregate inputs. The external bound is a recorded scalar.
The histograms support a decomposition of its gap, not regeneration of the
underlying per-target optimization problems. -/
namespace Observation

def robustness : IO Unit := do
  let hist ← readTable "Data/windows.csv" "duration_s,windows,target_maxima"
  let intervals ← readTable "Data/capacity.csv" "original_s,inner_s"
  check (intervals.size == 75 && intervals.all (fun a => a[0]! ≥ 7829 && a[1]! == a[0]!-60))
    "Unexpected station interval"
  for i in [:hist.size] do
    let r := hist[i]!
    check (r[0]! == Int.ofNat i && r[1]! ≥ 0 && r[2]! ≥ 0) "Invalid duration histogram"
    if i < 120 then check (r[1]! == 0) "Window below minimum duration"
  check (hist.size > 120 && hist[120]![1]! == 830 && hist[0]![2]! == 2) "Histogram mismatch"
  IO.println "Window erosion | seconds per side, windows, eligible targets, aggregate seconds"
  let cases : List (Int × Int × Int) :=
    [(0,575345,9998), (1,573658,9998), (2,571979,9998),
     (5,566782,9998), (10,558048,9997), (30,522431,9991)]
  for (h,n,t) in cases do
    let mut nw : Int := 0
    let mut nt : Int := 0
    for r in hist do
      if r[0]! ≥ 120+2*h then
        nw := nw+r[1]!
        nt := nt+r[2]!
    let cap := intervals.foldl (fun s r => s + r[0]! - 2*h) 0
    check (nw == n && nt == t && cap == 2470960-150*h) "Window erosion mismatch"
    IO.println s!"  {h}, {nw}, {nt}, {cap}"

def gapReport (m : Instance) : IO Unit := do
  let rows ← readTable "Data/buckets.csv" "price_scaled,capacity,used,frequency"
  let scale : Int := 100000
  let certificate : Int := 1266715281220
  let mut available : Int := 0
  let mut used : Int := 0
  let mut pc : Int := 0
  let mut pu : Int := 0
  for r in rows do
    let (p,c,u,n) := (r[0]!, r[1]!, r[2]!, r[3]!)
    check (0 ≤ p && p ≤ 6*scale && 0 ≤ u && u ≤ c && c ≤ 30 && n > 0) "Invalid bucket"
    available := available+c*n
    used := used+u*n
    pc := pc+p*c*n
    pu := pu+p*u*n
  let idle := pc-pu
  let chain := certificate-m.score*scale-idle
  let upper := certificate/scale
  check (available == 2470960 && used == 2461860 && upper == 12667152 &&
    idle == 3349995219 && chain == 62473486001) "Price decomposition mismatch"
  IO.println s!"Archived integer upper bound {upper}/300 | unused capacity {available-used} s"
  IO.println s!"Gap in 1/30000000 score units | capacity {idle} | target chains {chain}"

end Observation

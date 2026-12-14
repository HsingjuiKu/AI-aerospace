import Std

/-!
# Algebra of the speed budget and two-body coast

Here Rat is the exact coordinate field. Quantities with a time derivative
are first-order coefficients at one epoch. The theorems state the algebra
implied by the dynamics. The two-body model and the measured integrals enter
as hypotheses. Cross multiplication makes the domain of each identity clear.
-/
namespace Ascent.Physics

/-- A projected acceleration is the sum of four signed contributions.
The thrust contribution is split into its magnitude and its steering loss. -/
def increment (thrust turn air gravity : Rat) := thrust - turn - air - gravity

theorem projected_acceleration (a cosine drag g : Rat) :
    a * cosine - drag - g = increment a (a*(1-cosine)) drag g := by
  unfold increment
  grind

theorem ledger_add (a b c d e f g h : Rat) :
    increment (a+e) (b+f) (c+g) (d+h) = increment a b c d + increment e f g h := by
  unfold increment
  grind

theorem ledger_difference (t₁ s₁ a₁ g₁ t₂ s₂ a₂ g₂ : Rat) :
    increment t₂ s₂ a₂ g₂ - increment t₁ s₁ a₁ g₁ =
    (t₂-t₁) + (s₁-s₂) + (a₁-a₂) + (g₁-g₂) := by
  unfold increment
  grind

/-- Twice the specific orbital energy. The radial coordinate is represented
by its reciprocal. This also avoids an artificial division at zero radius. -/
def energy2 (mu invR speed : Rat) := speed*speed - 2*mu*invR

theorem along_track_impulse (mu u v dv : Rat) :
    energy2 mu u (v+dv) - energy2 mu u v = 2*v*dv + dv*dv := by
  unfold energy2
  grind

theorem impulse_difference (mu u₁ u₂ v₁ v₂ dv : Rat) :
    (energy2 mu u₁ (v₁+dv) - energy2 mu u₁ v₁) -
    (energy2 mu u₂ (v₂+dv) - energy2 mu u₂ v₂) = 2*(v₁-v₂)*dv := by
  rw [along_track_impulse, along_track_impulse]
  grind

/-- In planar polar coordinates the radial and transverse equations imply
zero energy rate and zero angular momentum rate. The radial acceleration
includes the geometric centrifugal term in the moving polar frame. -/
theorem polar_invariants (r u radial transverse drad dtrans mu : Rat)
    (inv : r*u = 1)
    (radialLaw : drad = transverse*transverse*u - mu*u*u)
    (transverseLaw : dtrans = -radial*transverse*u) :
    radial*drad + transverse*dtrans + mu*radial*u*u = 0 ∧
    radial*transverse + r*dtrans = 0 := by
  rw [radialLaw, transverseLaw]
  constructor
  · grind
  · have h : r*(-radial*transverse*u) = -(radial*transverse)*(r*u) := by grind
    rw [h, inv]
    grind

theorem coast_drop {mu u₁ u₂ v₁ v₂ : Rat}
    (h : energy2 mu u₁ v₁ = energy2 mu u₂ v₂) :
    (v₁-v₂)*(v₁+v₂) = 2*mu*(u₁-u₂) := by
  unfold energy2 at h
  grind

theorem coast_drop_quotient {mu u₁ u₂ v₁ v₂ : Rat}
    (h : energy2 mu u₁ v₁ = energy2 mu u₂ v₂) (den : v₁ + v₂ ≠ 0) :
    v₁-v₂ = 2*mu*(u₁-u₂)/(v₁+v₂) := by
  rw [← coast_drop h, Rat.mul_div_cancel den]

/-- Eccentric anomaly is represented by its cosine c and sine s.
After multiplication by r² the radial and transverse speed terms become
mu*a*e²*s² and mu*a*(1-e²). Their sum gives vis-viva. -/
theorem anomaly_speed (a e c s : Rat) (circle : s*s + c*c = 1) :
    a*(e*e*s*s + (1-e*e)) = a*(1-e*c)*(1+e*c) := by
  have t : s*s = 1-c*c := by grind
  have k : e*e*s*s = e*e*(s*s) := by grind
  rw [k, t]
  grind

theorem apsides (a e : Rat) :
    a*(1-e) + a*(1+e) = 2*a ∧
    (a*(1-e))*(a*(1+e)) = a*a*(1-e*e) := by grind

/-- Eliminate the common scale 2*mu/(rp+ra) between the speed and
angular-momentum identities. c2 denotes the squared flight-path cosine. -/
theorem apsidal_relation {r rp ra c2 k v2 h2 : Rat} (hk : k ≠ 0)
    (vis : r*v2 = k*(rp+ra-r)) (moment : h2 = r*(r*v2)*c2)
    (ellipse : h2 = k*(rp*ra)) :
    rp*ra = r*(rp+ra-r)*c2 := by
  rw [vis] at moment
  have eq : k*(rp*ra) = k*(r*(rp+ra-r)*c2) := by
    rw [← ellipse, moment]
    grind
  rw [Rat.mul_comm k, Rat.mul_comm k] at eq
  have div := congrArg (fun t : Rat => t/k) eq
  simpa only [Rat.mul_div_cancel hk] using div

theorem remaining_height {r rp ra c2 : Rat}
    (orbit : rp*ra = r*(rp+ra-r)*c2) :
    (ra-r)*(r*c2-rp) = r*rp*(1-c2) := by grind

theorem height_quotient {r rp ra c2 : Rat} (orbit : rp*ra = r*(rp+ra-r)*c2)
    (den : r*c2-rp ≠ 0) : ra-r = r*rp*(1-c2)/(r*c2-rp) := by
  rw [← remaining_height orbit, Rat.mul_div_cancel den]

/-- With t = sin²(gamma), D = r-rp and N = r*rp, the exact correction
to the leading N*t/D term is N*r*t²/(D*(D-r*t)). -/
theorem height_remainder {D N r t h : Rat} (exactHeight : h*(D-r*t) = N*t) :
    (h*D-N*t)*(D-r*t) = N*r*t*t := by
  have id : (h*D-N*t)*(D-r*t) = (h*(D-r*t))*D - N*t*(D-r*t) := by grind
  rw [id, exactHeight]
  grind

def meanAnomaly (E ecc sine : Rat) := E-ecc*sine

theorem elapsed_phase {n dt E₁ E₂ e s₁ s₂ : Rat}
    (clock : n*dt = meanAnomaly E₂ e s₂ - meanAnomaly E₁ e s₁) :
    n*dt = (E₂-E₁) - e*(s₂-s₁) := by
  rw [clock]
  unfold meanAnomaly
  grind

theorem event_alignment (eventStart first last : Rat) :
    (last-eventStart) - (last-first) = first-eventStart := by grind

/-- The two measured endpoint masses give the same payload, in centi-kg. -/
theorem mass_budget :
    (46766452 : Int)-45700000 = 1066452 ∧
    (1766452 : Int)-700000 = 1066452 ∧
    (1066452 : Int)-821470 = 244982 ∧
    (1027566 : Int)-821470 = 206096 := by decide

/-- The old layout's three phase experiments are in hundredths of a kg.
The sums below are twice the even shift and twice the odd shift. -/
theorem phase_components :
    (1064623 : Int)+1064542-2*1064413 = 339 ∧ (1064623 : Int)-1064542 = 81 := by decide

end Ascent.Physics

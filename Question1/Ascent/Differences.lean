import Std

/-! Finite differences for a second-order chart. Identities are written in
numerator form so the error amplification at a small step is explicit. -/
namespace Ascent.Differences

def poly (a b c d e f x y : Rat) :=
  a + b*x + c*y + d*x*x + e*x*y + f*y*y

theorem central_linear (a b c d e f h : Rat) :
    poly a b c d e f h 0 - poly a b c d e f (-h) 0 = 2*h*b := by
  unfold poly
  grind

theorem central_diagonal (a b c d e f h : Rat) :
    poly a b c d e f h 0 - 2*poly a b c d e f 0 0 + poly a b c d e f (-h) 0 =
    h*h*(2*d) := by
  unfold poly
  grind

theorem four_corners (a b c d e f h : Rat) :
    poly a b c d e f h h - poly a b c d e f h (-h) -
    poly a b c d e f (-h) h + poly a b c d e f (-h) (-h) = 4*h*h*e := by
  unfold poly
  grind

theorem projected_curvature (a b c d e f u v h : Rat) :
    poly a b c d e f (h*u) (h*v) =
    a + h*(b*u+c*v) + h*h*(d*u*u+e*u*v+f*v*v) := by
  unfold poly
  grind

/-- On a quartic, the neglected odd term in the centered gradient is
d*h² and the neglected even term in the second derivative is 2*e*h². -/
def quartic (a b c d e t : Rat) := a+t*(b+t*(c+t*(d+t*e)))

theorem truncation (a b c d e h : Rat) :
    quartic a b c d e h - quartic a b c d e (-h) = 2*h*(b+d*h*h) ∧
    quartic a b c d e h - 2*a + quartic a b c d e (-h) = h*h*(2*c+2*e*h*h) := by
  unfold quartic
  constructor <;> grind

theorem measurement_error {l m r eps : Rat}
    (left : -eps ≤ l ∧ l ≤ eps) (mid : -eps ≤ m ∧ m ≤ eps)
    (right : -eps ≤ r ∧ r ≤ eps) :
    (-2*eps ≤ r-l ∧ r-l ≤ 2*eps) ∧
    (-4*eps ≤ r-2*m+l ∧ r-2*m+l ≤ 4*eps) := by grind

/-- A two-direction Richardson combination cancels a shared h² term.
It requires the same model and branch at both step sizes. -/
theorem cancel_quadratic_error (v c h : Rat) :
    4*(v+c*h*h) - (v+c*(2*h)*(2*h)) = 3*v := by grind

/-- Twenty-eight axial samples and four corners per unordered pair. -/
theorem evaluations : 2*14 + 4*(14*13/2) = (392 : Nat) := by decide

end Ascent.Differences

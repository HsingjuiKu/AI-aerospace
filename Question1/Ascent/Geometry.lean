import Std

/-!
# Ascent geometry over exact rational coordinates

This file proves the finite-dimensional algebra behind the paper's local
model. A regular chart supplies a right inverse of the active Jacobian and
a frame for its kernel. The dimension statement is proved by taking traces.
Second derivatives are represented by their coefficients at the base point.
The jet identities express the chain rule through order two. Existence of a
smooth chart and accuracy of numerical derivatives are separate analytic
and numerical questions.

All dimensions are arbitrary until the 29-by-15 specialization. Every
coordinate, including the design scale, is interpreted in the same chart.
-/

namespace Ascent.Geometry

attribute [local simp] Rat.add_zero Rat.zero_add Rat.le_refl Fin.succ_ne_zero

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (m n : Nat) := Fin m → Vec n

/-- Finite sum in coordinate order. -/
def total : (n : Nat) → Vec n → Rat
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun j => f j.succ)

variable {m n k : Nat}

def zero (n : Nat) : Vec n := fun _ => 0
def plus (x y : Vec n) : Vec n := fun i => x i + y i
def minus (x y : Vec n) : Vec n := fun i => x i - y i
def scale (a : Rat) (x : Vec n) : Vec n := fun i => a * x i
def basis (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
def dot (x y : Vec n) : Rat := total n (fun i => x i * y i)
def mul (A : Mat m n) (x : Vec n) : Vec m := fun i => dot (A i) x
def trans (A : Mat m n) : Mat n m := fun j i => A i j

@[simp] theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem total_ones (n : Nat) : total n (fun _ => 1) = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih]
    grind

theorem total_add (x y : Vec n) :
    total n (fun i => x i + y i) = total n x + total n y := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => x i.succ) (fun i => y i.succ)]
    grind

theorem total_scale (a : Rat) (x : Vec n) :
    total n (fun i => a * x i) = a * total n x := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => x i.succ)]
    grind

theorem total_interchange (f : Fin n → Fin m → Rat) :
    total n (fun i => total m (f i)) =
      total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total m (f 0) + total n (fun i => total m (f i.succ)) =
      total m (fun j => f 0 j + total n (fun i => f i.succ j))
    rw [total_add, ih (fun i => f i.succ)]

theorem total_one_index (x : Vec n) (i : Fin n) :
    total n (fun j => if j = i then x j else 0) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [total]
    · simp [total, Ne.symm (Fin.succ_ne_zero j), ih (fun a => x a.succ) j]

theorem dot_basis (x : Vec n) (i : Fin n) : dot x (basis i) = x i := by
  unfold dot
  rw [← total_one_index x i]
  congr 1
  funext j
  by_cases h : j = i <;> simp [basis, h]

theorem dot_swap (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  congr 1
  funext i
  grind

theorem dot_add (x y z : Vec n) :
    dot x (plus y z) = dot x y + dot x z := by
  unfold dot plus
  rw [← total_add]
  congr 1
  funext i
  grind

theorem dot_scale (x y : Vec n) (a : Rat) :
    dot x (scale a y) = a * dot x y := by
  unfold dot scale
  rw [← total_scale]
  congr 1
  funext i
  grind

theorem mul_add (A : Mat m n) (x y : Vec n) :
    mul A (plus x y) = plus (mul A x) (mul A y) := by
  funext i
  exact dot_add _ _ _

theorem mul_scale (A : Mat m n) (a : Rat) (x : Vec n) :
    mul A (scale a x) = scale a (mul A x) := by
  funext i
  exact dot_scale _ _ _

theorem mul_sub (A : Mat m n) (x y : Vec n) :
    mul A (minus x y) = minus (mul A x) (mul A y) := by
  have h (u v : Vec n) : minus u v = plus u (scale (-1) v) := by
    funext i
    unfold minus plus scale
    grind
  rw [h, mul_add, mul_scale]
  funext i
  unfold minus plus scale
  grind

@[simp] theorem mul_zero (A : Mat m n) : mul A (zero n) = zero m := by
  funext i
  simp [mul, dot, zero]

/-- Move a matrix to the other side of a bilinear pairing. -/
theorem adjoint (A : Mat m n) (x : Vec m) (y : Vec n) :
    dot x (mul A y) = dot (mul (trans A) x) y := by
  unfold mul trans dot
  simp only [← total_scale]
  rw [total_interchange (fun i j => x i * (A i j * y j))]
  congr 1
  funext j
  rw [Rat.mul_comm _ (y j), ← total_scale]
  congr 1
  funext i
  grind

/-- tr(AB) = tr(BA), including the case of rectangular matrices. -/
theorem trace_cycle (A : Mat m n) (B : Mat n m) :
    total m (fun i => mul A (mul B (basis i)) i) =
      total n (fun j => mul B (mul A (basis j)) j) := by
  have col {u v : Nat} (C : Mat u v) (i : Fin v) :
      mul C (basis i) = fun j => C j i := by
    funext j
    exact dot_basis _ _
  simp only [col]
  unfold mul dot
  rw [total_interchange (fun i j => A i j * B j i)]
  congr 1
  funext j
  congr 1
  funext i
  grind

/-- A full-row-rank Jacobian with a chosen right inverse. -/
structure Regular (n m : Nat) where
  J : Mat m n
  R : Mat n m
  right : ∀ y, mul J (mul R y) = y

namespace Regular

variable (F : Regular n m)

def normal (x : Vec n) := mul F.R (mul F.J x)
def project (x : Vec n) := minus x (F.normal x)

theorem onto (y : Vec m) : ∃ x, mul F.J x = y :=
  ⟨mul F.R y, F.right y⟩

theorem project_tangent (x : Vec n) : mul F.J (F.project x) = zero m := by
  rw [project, normal, mul_sub, F.right]
  funext i
  unfold minus zero
  grind

theorem project_fixes (x : Vec n) (hx : mul F.J x = zero m) :
    F.project x = x := by
  rw [project, normal, hx, mul_zero]
  funext i
  unfold minus zero
  grind

theorem project_twice (x : Vec n) : F.project (F.project x) = F.project x :=
  F.project_fixes _ (F.project_tangent x)

theorem decompose (x : Vec n) : plus (F.project x) (F.normal x) = x := by
  funext i
  unfold plus project minus
  grind

/-- The tangent component and the coordinates of the normal component
are unique even if the chosen projection is oblique. -/
theorem split_unique (x t : Vec n) (y : Vec m) (ht : mul F.J t = zero m)
    (hx : plus t (mul F.R y) = x) :
    y = mul F.J x ∧ t = F.project x := by
  subst x
  rw [mul_add, ht, F.right]
  have hz : plus (zero m) y = y := by funext i; simp [plus, zero]
  rw [hz, project, normal, mul_add, ht, F.right, hz]
  refine ⟨rfl, ?_⟩
  funext i
  unfold minus plus
  grind

/-- For the Euclidean pseudoinverse, image R is perpendicular to ker J. -/
def Orthogonal : Prop :=
  ∀ t y, mul F.J t = zero m → dot t (mul F.R y) = 0

/-- A right inverse whose columns lie in the row space yields the
Euclidean normal correction. For a full-row-rank matrix this is the
factorization R = Jᵀ (J Jᵀ)⁻¹. -/
theorem orthogonal_of_row_space
    (hr : ∀ y, ∃ b, mul F.R y = mul (trans F.J) b) : F.Orthogonal := by
  intro t y ht
  obtain ⟨b, e⟩ := hr y
  rw [e, dot_swap, ← adjoint, ht]
  simp [dot, zero]

theorem pythagoras (ho : F.Orthogonal) (x : Vec n) :
    dot x x = dot (F.project x) (F.project x) + dot (F.normal x) (F.normal x) := by
  have cross : dot (F.project x) (F.normal x) = 0 :=
    ho _ _ (F.project_tangent x)
  calc
    dot x x = dot (plus (F.project x) (F.normal x)) (plus (F.project x) (F.normal x)) := by
      rw [F.decompose]
    _ = _ := by
      rw [dot_add, dot_swap _ (F.project x), dot_add,
        dot_swap (plus _ _) (F.normal x), dot_add,
        dot_swap (F.normal x) (F.project x), cross]
      simp

/-- Coordinates on the tangent factor. The two inverse identities say
that these coordinates reconstruct precisely the projected displacement. -/
structure Frame (F : Regular n m) (k : Nat) where
  Z : Mat n k
  W : Mat k n
  left : ∀ p, mul W (mul Z p) = p
  reconstruct : ∀ x, mul Z (mul W x) = F.project x

namespace Frame

variable {F : Regular n m} (C : F.Frame k)

theorem tangent (p : Vec k) : mul F.J (mul C.Z p) = zero m := by
  have h := C.reconstruct (mul C.Z p)
  rw [C.left] at h
  have ht := F.project_tangent (mul C.Z p)
  rw [← h] at ht
  exact ht

theorem kernel_coordinates (x : Vec n) :
    mul F.J x = zero m ↔ ∃ p, mul C.Z p = x := by
  constructor
  · intro hx
    exact ⟨mul C.W x, (C.reconstruct x).trans (F.project_fixes x hx)⟩
  · rintro ⟨p, rfl⟩
    exact C.tangent p

/-- Rank-nullity for a split Jacobian. Taking traces avoids making
the required dimension an assumption of the frame. -/
theorem dimension (C : F.Frame k) : k + m = n := by
  have h (i : Fin n) :
      mul C.Z (mul C.W (basis i)) i + mul F.R (mul F.J (basis i)) i = 1 := by
    rw [C.reconstruct]
    exact (congrFun (F.decompose (basis i)) i).trans (by simp [basis])
  have e : total n (fun i => mul C.Z (mul C.W (basis i)) i +
        mul F.R (mul F.J (basis i)) i) = total n (fun _ => 1) := by
    exact congrArg (total n) (funext h)
  rw [total_add, trace_cycle, trace_cycle F.R F.J] at e
  simp only [C.left, F.right, basis, if_true, total_ones] at e
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_add, e]

theorem ascent_dimension {A : Regular 29 15} (C₁ : A.Frame k) : k = 14 := by
  have h := C₁.dimension
  omega

end Frame
end Regular

/-! ## The quadratic jet of the local chart

At a regular base point, let H i be the second derivative of the i-th
constraint. A curve with velocity v and acceleration b preserves the
constraints through order two precisely when J v and J b + H[v,v]
vanish. Here b is the second derivative, so the polynomial coefficient
of t² is b/2. For two directions the mixed derivative has no factor 1/2.
-/

abbrev Hessians (m n : Nat) := Fin m → Mat n n

def mixed (H : Hessians m n) (v w : Vec n) : Vec m :=
  fun i => dot v (mul (H i) w)

structure Jet (n : Nat) where
  velocity : Vec n
  acceleration : Vec n

def Jet.feasible (p : Jet n) (F : Regular n m) (H : Hessians m n) : Prop :=
  mul F.J p.velocity = zero m ∧
  plus (mul F.J p.acceleration) (mixed H p.velocity p.velocity) = zero m

def Jet.constantPayload (p : Jet n) (a : Vec n) : Prop :=
  dot a p.velocity = 0 ∧ dot a p.acceleration = 0

namespace Regular.Frame

variable {F : Regular n m} (C : F.Frame k) (H : Hessians m n)

/-- The normal correction induced by two tangent inputs. -/
def correction (p q : Vec k) : Vec n :=
  scale (-1) (mul F.R (mixed H (mul C.Z p) (mul C.Z q)))

theorem correction_solves (p q : Vec k) :
    plus (mul F.J (C.correction H p q)) (mixed H (mul C.Z p) (mul C.Z q)) = zero m := by
  rw [correction, mul_scale, F.right]
  funext i
  unfold plus scale zero
  grind

/-- Every solution has the same normal component. This specializes to
uniqueness when the mixed derivative is required to be normal. -/
theorem forced_normal (p q : Vec k) (b : Vec n)
    (h : plus (mul F.J b) (mixed H (mul C.Z p) (mul C.Z q)) = zero m) :
    F.normal b = C.correction H p q := by
  have hb : mul F.J b = scale (-1) (mixed H (mul C.Z p) (mul C.Z q)) := by
    funext i
    have hi := congrFun h i
    unfold plus zero at hi
    unfold scale
    grind
  rw [Regular.normal, hb, mul_scale, correction]

/-- Formal first and second derivatives of the chart along a straight
tangent line. No analytic convergence of an iterative solver is assumed. -/
def retractJet (p : Vec k) : Jet n := ⟨mul C.Z p, C.correction H p p⟩

theorem retract_feasible (p : Vec k) : (C.retractJet H p).feasible F H :=
  ⟨C.tangent p, C.correction_solves H p p⟩

def gradient (a : Vec n) := mul (trans C.Z) a
def curvature (a : Vec n) (p q : Vec k) := dot a (C.correction H p q)

theorem pullback_first (a : Vec n) (p : Vec k) :
    dot a (C.retractJet H p).velocity = dot (C.gradient a) p :=
  adjoint C.Z a p

/-- With beta = Rᵀa the Hessian of a linear payload restricted to the
chart is the negative beta-weighted sum of the constraint Hessians. -/
theorem pullback_second (a : Vec n) (p q : Vec k) :
    C.curvature H a p q =
      -total m (fun i => mul (trans F.R) a i * dot (mul C.Z p) (mul (H i) (mul C.Z q))) := by
  rw [curvature, correction, dot_scale, adjoint F.R]
  change (-1 : Rat) * dot (mul (trans F.R) a) (mixed H (mul C.Z p) (mul C.Z q)) =
    -dot (mul (trans F.R) a) (mixed H (mul C.Z p) (mul C.Z q))
  grind

theorem curvature_symmetric
    (hs : ∀ i, trans (H i) = H i) (a : Vec n) (p q : Vec k) :
    C.curvature H a p q = C.curvature H a q p := by
  rw [C.pullback_second, C.pullback_second]
  congr 2
  funext i
  rw [adjoint (H i) (mul C.Z p), hs, dot_swap (mul (H i) _)]

/-- A tangent acceleration can be added without changing feasibility
through second order. This is the degree of freedom used to preserve
payload along a regular level set. -/
def curveJet (p b : Vec k) : Jet n :=
  ⟨mul C.Z p, plus (mul C.Z b) (C.correction H p p)⟩

theorem curve_feasible (p b : Vec k) : (C.curveJet H p b).feasible F H := by
  refine ⟨C.tangent p, ?_⟩
  change plus (mul F.J (plus (mul C.Z b) (C.correction H p p)))
    (mixed H (mul C.Z p) (mul C.Z p)) = _
  have hz (y : Vec m) : plus (zero m) y = y := by funext i; simp [plus, zero]
  rw [mul_add, C.tangent, hz, C.correction_solves]

theorem curve_second (a : Vec n) (p b : Vec k) :
    dot a (C.curveJet H p b).acceleration =
      dot (C.gradient a) b + C.curvature H a p p := by
  change dot a (plus (mul C.Z b) (C.correction H p p)) = _
  rw [dot_add, adjoint C.Z]
  rfl

def levelAcceleration (a : Vec n) (p : Vec k) :=
  scale (-(C.curvature H a p p) / dot (C.gradient a) (C.gradient a)) (C.gradient a)

/-- Isopayload correction. For v with gᵀv = 0 and gᵀg nonzero, use
the acceleration -(vᵀH_M v)g/(gᵀg) in tangent coordinates. The resulting
ambient jet preserves all active equalities and payload through order two. -/
theorem isopayload (a : Vec n) (p : Vec k)
    (hp : dot (C.gradient a) p = 0)
    (hg : dot (C.gradient a) (C.gradient a) ≠ 0) :
    let path := C.curveJet H p (C.levelAcceleration H a p)
    path.feasible F H ∧ path.constantPayload a := by
  refine ⟨C.curve_feasible H p _, ?_, ?_⟩
  · exact (adjoint C.Z a p).trans hp
  · rw [C.curve_second, levelAcceleration, dot_scale, Rat.div_mul_cancel hg]
    grind

end Regular.Frame

/-! ## A linear coordinate chart for a regular isopayload level

In the tangent coordinates of the active constraints, reorder coordinates
so a nonzero gradient entry comes first. Dropping this pivot is a bijection
from the zero-first-variation directions to the other k coordinates.
For the 14-dimensional chart this leaves exactly 13 free coordinates.
-/

namespace Level

def drop (x : Vec (k+1)) : Vec k := fun i => x i.succ

def lift (g : Vec (k+1)) (v : Vec k) : Vec (k+1) :=
  Fin.cases (-(dot (drop g) v) / g 0) v

theorem drop_lift (g : Vec (k+1)) (v : Vec k) : drop (lift g v) = v := by
  funext i
  simp [drop, lift]

theorem dot_head (g x : Vec (k+1)) : dot g x = g 0 * x 0 + dot (drop g) (drop x) := rfl

theorem lift_tangent (g : Vec (k+1)) (hg : g 0 ≠ 0) (v : Vec k) :
    dot g (lift g v) = 0 := by
  rw [dot_head, drop_lift, Rat.mul_comm (g 0)]
  change -(dot (drop g) v) / g 0 * g 0 + dot (drop g) v = 0
  rw [Rat.div_mul_cancel hg]
  grind

theorem lift_drop (g x : Vec (k+1)) (hg : g 0 ≠ 0) (hx : dot g x = 0) :
    lift g (drop x) = x := by
  rw [dot_head] at hx
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(dot (drop g) (drop x)) / g 0 = x 0
    have h : -(dot (drop g) (drop x)) = x 0 * g 0 := by grind
    rw [h, Rat.mul_div_cancel hg]
  · simp [lift, drop]

theorem thirteen_coordinates (g : Vec 14) (hg : g 0 ≠ 0) :
    (∀ v : Vec 13, dot g (lift g v) = 0 ∧ drop (lift g v) = v) ∧
    (∀ x : Vec 14, dot g x = 0 → lift g (drop x) = x) :=
  ⟨fun v => ⟨lift_tangent g hg v, drop_lift g v⟩, fun x hx => lift_drop g x hg hx⟩

end Level

/-! ## Spectral concentration and directional sensitivity

Coordinates in this section are already expressed in an orthonormal
eigenbasis. The same mask can be applied to the eigenvalues, a gradient,
or a unit step. The first ratio measures squared Frobenius energy; the
other two measure squared lengths. The Taylor increment has one half of
the directional curvature as its quadratic coefficient.
-/

namespace Spectrum

def restrictTo (keep : Fin n → Bool) (x : Vec n) : Vec n :=
  fun i => if keep i then x i else 0

def tail (keep : Fin n → Bool) (x : Vec n) : Vec n :=
  fun i => if keep i then 0 else x i

def energy (x : Vec n) := dot x x

def fraction (keep : Fin n → Bool) (x : Vec n) :=
  energy (restrictTo keep x) / energy x

def quadratic (spectrum v : Vec n) :=
  total n (fun i => spectrum i * (v i * v i))

theorem split_energy (keep : Fin n → Bool) (x : Vec n) :
    energy x = energy (restrictTo keep x) + energy (tail keep x) := by
  unfold energy dot restrictTo tail
  rw [← total_add]
  congr 1
  funext i
  cases keep i <;> simp

theorem total_mono (x y : Vec n) (h : ∀ i, x i ≤ y i) :
    total n x ≤ total n y := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have h₀ := h 0
    have h₁ := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ)
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hnn := Rat.mul_nonneg hn hn
    grind

theorem energy_nonneg (x : Vec n) : 0 ≤ energy x := by
  have h : total n (fun _ => 0) ≤ total n (fun i => x i * x i) := by
    apply total_mono
    intro i
    exact square_nonneg (x i)
  rw [total_zero] at h
  exact h

theorem fraction_bounds (keep : Fin n → Bool) (x : Vec n) (hx : 0 < energy x) :
    0 ≤ fraction keep x ∧ fraction keep x ≤ 1 := by
  have h := split_energy keep x
  have hr := energy_nonneg (restrictTo keep x)
  have ht := energy_nonneg (tail keep x)
  unfold fraction
  constructor
  · rw [← Rat.not_lt, Rat.div_lt_iff hx]
    grind
  · rw [← Rat.not_lt, Rat.lt_div_iff hx]
    grind

/-- An omitted direction can carry all first-order sensitivity. This is
independent of how much curvature the retained eigenvalues explain. -/
theorem zero_retention (keep : Fin n → Bool) (x : Vec n)
    (h : ∀ i, keep i = true → x i = 0) : fraction keep x = 0 := by
  have e : restrictTo keep x = zero n := by
    funext i
    cases hi : keep i with
    | false => simp [restrictTo, zero, hi]
    | true => simp [restrictTo, zero, hi, h i hi]
  rw [fraction, e]
  simp [energy, dot, zero, Rat.div_def]

theorem omitted_quadratic (keep : Fin n → Bool) (spectrum v : Vec n) :
    quadratic spectrum v - quadratic (restrictTo keep spectrum) v =
      quadratic spectrum (tail keep v) := by
  have e : quadratic spectrum v =
      quadratic (restrictTo keep spectrum) v + quadratic spectrum (tail keep v) := by
    unfold quadratic restrictTo tail
    rw [← total_add]
    congr 1
    funext i
    cases keep i <;> simp
  grind

/-- Bound the loss of directional curvature using the omitted squared
step and the extreme eigenvalues in the omitted subspace. -/
theorem tail_bounds (keep : Fin n → Bool) (spectrum v : Vec n) (lo hi : Rat)
    (hb : ∀ i, keep i = false → lo ≤ spectrum i ∧ spectrum i ≤ hi) :
    let delta := quadratic spectrum v - quadratic (restrictTo keep spectrum) v
    lo * energy (tail keep v) ≤ delta ∧ delta ≤ hi * energy (tail keep v) := by
  dsimp only
  rw [omitted_quadratic]
  unfold quadratic energy dot
  rw [← total_scale, ← total_scale hi]
  have bound (i : Fin n) :
      lo * (tail keep v i * tail keep v i) ≤ spectrum i * (tail keep v i * tail keep v i) ∧
      spectrum i * (tail keep v i * tail keep v i) ≤ hi * (tail keep v i * tail keep v i) := by
    cases h : keep i with
    | true => simp [tail, h]
    | false =>
      have sq := square_nonneg (tail keep v i)
      exact ⟨Rat.mul_le_mul_of_nonneg_right (hb i h).1 sq,
        Rat.mul_le_mul_of_nonneg_right (hb i h).2 sq⟩
  exact ⟨total_mono _ _ (fun i => (bound i).1), total_mono _ _ (fun i => (bound i).2)⟩

end Spectrum

end Ascent.Geometry

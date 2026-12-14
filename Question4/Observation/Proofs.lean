import Std

/-!
# Fixed-order observation scheduling

All times, slacks and objective units are integers. A constraint arc u → v
encodes x(v) - x(u) ≥ lag. Its natural-number weight is a proposed dual
flow, possibly zero. A job is an arc from its finish to its start with the
job priority as weight. Thus its contribution to `flux` is weighted duration.

The results are independent of the number of jobs, the choice of endpoint
labels and the algorithm that finds a flow. Lists count parallel arcs and
repeated jobs with multiplicity. The constant bonus for choosing the jobs
(e.g. 60 times the sum of priorities) cancels in every comparison.
-/

namespace Observation.Proofs

variable {V : Type}

structure Arc (V : Type) where
  tail : V
  head : V
  lag : Int
  weight : Nat

abbrev Time (V : Type) := V → Int

def slack (x : Time V) (a : Arc V) : Int :=
  x a.head - x a.tail - a.lag

def Feasible (edges : List (Arc V)) (x : Time V) : Prop :=
  ∀ a ∈ edges, 0 ≤ slack x a

/-- The objective in integer units, excluding its constant term. -/
def flux (jobs : List (Arc V)) (x : Time V) : Int :=
  match jobs with
  | [] => 0
  | a :: rest => (a.weight : Int) * (x a.tail - x a.head) + flux rest x

/-- The dual bound, excluding the same constant term. -/
def bound (edges : List (Arc V)) : Int :=
  match edges with
  | [] => 0
  | a :: rest => -((a.weight : Int) * a.lag) + bound rest

def loss (edges : List (Arc V)) (x : Time V) : Int :=
  match edges with
  | [] => 0
  | a :: rest => (a.weight : Int) * slack x a + loss rest x

/-- Equality is required on the support of the certificate. -/
def TightSupport (edges : List (Arc V)) (x : Time V) : Prop :=
  ∀ a ∈ edges, 0 < a.weight → slack x a = 0

section Balance
variable [DecidableEq V]

/-- Signed contribution to the local node balance, including loops. -/
def incidence (a : Arc V) (i : V) : Int :=
  (if a.tail = i then (a.weight : Int) else 0) -
  (if a.head = i then (a.weight : Int) else 0)

def balance (edges : List (Arc V)) (i : V) : Int :=
  match edges with
  | [] => 0
  | a :: rest => incidence a i + balance rest i

def Balanced (jobs edges : List (Arc V)) : Prop :=
  ∀ i, balance jobs i = balance edges i

private def zeroAt (x : Time V) (i : V) : Time V :=
  fun j => if j = i then 0 else x j

private theorem removeNode (edges : List (Arc V)) (i : V) (x : Time V) :
    flux edges x = flux edges (zeroAt x i) + balance edges i * x i := by
  induction edges with
  | nil => simp [flux, balance]
  | cons a rest ih =>
    have step :
        (a.weight : Int) * (x a.tail - x a.head) =
          (a.weight : Int) * (zeroAt x i a.tail - zeroAt x i a.head) +
            incidence a i * x i := by
      by_cases h : a.tail = i <;> by_cases k : a.head = i <;>
        simp [zeroAt, incidence, h, k, Int.mul_sub, Int.neg_mul, Int.mul_neg] <;> omega
    rw [flux, flux, balance, Int.add_mul, ih, step]
    omega

private def endpoints (edges : List (Arc V)) : List V :=
  (edges.map Arc.tail) ++ (edges.map Arc.head)

omit [DecidableEq V] in
private theorem zeroFlux (edges : List (Arc V)) (x : Time V)
    (hz : ∀ i ∈ endpoints edges, x i = 0) : flux edges x = 0 := by
  induction edges with
  | nil => rfl
  | cons a rest ih =>
    have ha := hz a.tail (by simp [endpoints])
    have hb := hz a.head (by simp [endpoints])
    have hr : ∀ i ∈ endpoints rest, x i = 0 := by
      intro i hi
      apply hz
      simp only [endpoints, List.mem_append, List.map_cons, List.mem_cons] at hi ⊢
      rcases hi with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    simp [flux, ha, hb, ih hr]

/-- Pointwise node balance suffices for equality of linear forms. Eliminate
one coordinate at a time; the support list need not be duplicate-free. -/
theorem flux_eq_of_balance {jobs edges : List (Arc V)}
    (h : Balanced jobs edges) (x : Time V) : flux jobs x = flux edges x := by
  let support := endpoints jobs ++ endpoints edges
  suffices aux : ∀ (todo : List V) (y : Time V),
      (∀ i ∈ support, i ∈ todo ∨ y i = 0) → flux jobs y = flux edges y by
    exact aux support x (fun _ hi => Or.inl hi)
  intro todo
  induction todo with
  | nil =>
    intro y hy
    have hz : ∀ i ∈ support, y i = 0 := by
      intro i hi
      simpa using hy i hi
    rw [zeroFlux jobs y (fun _ hi => hz _ (List.mem_append_left _ hi)),
        zeroFlux edges y (fun _ hi => hz _ (List.mem_append_right _ hi))]
  | cons i todo ih =>
    intro y hy
    have smaller : ∀ j ∈ support, j ∈ todo ∨ zeroAt y i j = 0 := by
      intro j hj
      by_cases eq : j = i
      · exact Or.inr (by simp [zeroAt, eq])
      · simpa [zeroAt, eq] using hy j hj
    rw [removeNode jobs i y, removeNode edges i y, h i, ih _ smaller]

end Balance

theorem loss_identity (edges : List (Arc V)) (x : Time V) :
    flux edges x + loss edges x = bound edges := by
  induction edges with
  | nil => rfl
  | cons a rest ih =>
    simp only [flux, loss, bound, slack, Int.mul_sub]
    omega

theorem loss_nonneg {edges : List (Arc V)} {x : Time V}
    (hx : Feasible edges x) : 0 ≤ loss edges x := by
  induction edges with
  | nil => exact Int.le_refl _
  | cons a rest ih =>
    have ha := hx a (by simp)
    have hr := ih (fun b hb => hx b (by simp [hb]))
    exact Int.add_nonneg (Int.mul_nonneg (by omega) ha) hr

theorem loss_zero_iff {edges : List (Arc V)} {x : Time V}
    (hx : Feasible edges x) : loss edges x = 0 ↔ TightSupport edges x := by
  induction edges with
  | nil => simp [loss, TightSupport]
  | cons a rest ih =>
    have hr : Feasible rest x := fun b hb => hx b (by simp [hb])
    have ha := hx a (by simp)
    have hp : 0 ≤ (a.weight : Int) * slack x a := Int.mul_nonneg (by omega) ha
    have hn := loss_nonneg hr
    rw [loss]
    constructor
    · intro hz b hb hw
      rcases List.mem_cons.mp hb with eq | mem
      · subst b
        apply Classical.byContradiction
        intro hne
        have := Int.mul_pos (show 0 < (a.weight : Int) by omega)
          (show 0 < slack x a by omega)
        omega
      · exact (ih hr).mp (by omega) b mem hw
    · intro ht
      have tail := (ih hr).mpr (fun b hb => ht b (by simp [hb]))
      by_cases hw : 0 < a.weight
      · simp [ht a (by simp) hw, tail]
      · simp [show a.weight = 0 by omega, tail]

def Optimal (jobs edges : List (Arc V)) (x : Time V) : Prop :=
  Feasible edges x ∧ ∀ y, Feasible edges y → flux jobs y ≤ flux jobs x

section Duality
variable [DecidableEq V] {jobs edges : List (Arc V)} {x y : Time V}

/-- Exact weak-duality gap at every assignment. -/
theorem dual_gap (h : Balanced jobs edges) (y : Time V) :
    bound edges - flux jobs y = loss edges y := by
  rw [flux_eq_of_balance h]
  have := loss_identity edges y
  omega

theorem weak_duality (h : Balanced jobs edges) (hy : Feasible edges y) :
    flux jobs y ≤ bound edges := by
  have := dual_gap h y
  have := loss_nonneg hy
  omega

/-- A feasible schedule and a balanced flow supported on its tight
constraints certify global optimality for the chosen order and windows. -/
theorem certified_optimal (h : Balanced jobs edges) (hx : Feasible edges x)
    (ht : TightSupport edges x) : Optimal jobs edges x := by
  refine ⟨hx, ?_⟩
  intro y hy
  have hx0 := (loss_zero_iff hx).mpr ht
  have := dual_gap h x
  have := weak_duality h hy
  omega

/-- Exact description of the optimal schedules using any one certificate. -/
theorem optimal_iff_tight (h : Balanced jobs edges) (hx : Feasible edges x)
    (ht : TightSupport edges x) (hy : Feasible edges y) :
    Optimal jobs edges y ↔ TightSupport edges y := by
  constructor
  · intro opt
    apply (loss_zero_iff hy).mp
    have := opt.2 x hx
    have := dual_gap h x
    have := dual_gap h y
    have := (loss_zero_iff hx).mpr ht
    have := loss_nonneg hy
    omega
  · exact certified_optimal h hy

end Duality

section Faces
variable {jobs edges : List (Arc V)} {x y : Time V}

/-- Integer schedules in the smallest face containing x retain *all*
equalities at x, including the equalities with zero certificate flow. -/
def InMinimalFace (edges : List (Arc V)) (x y : Time V) : Prop :=
  Feasible edges y ∧ ∀ a ∈ edges, slack x a = 0 → slack y a = 0

theorem minimal_implies_optimal [DecidableEq V] (h : Balanced jobs edges)
    (ht : TightSupport edges x) (hy : InMinimalFace edges x y) :
    Optimal jobs edges y :=
  certified_optimal h hy.1 (fun a ha hw => hy.2 a ha (ht a ha hw))

def shift (x d : Time V) : Time V := fun i => x i + d i

/-- A feasible two-sided perturbation has equal displacement at both
ends of every active arc. Conversely, the per-arc intervals below suffice. -/
theorem two_sided_iff (edges : List (Arc V)) (x d : Time V) :
    (Feasible edges (shift x d) ∧ Feasible edges (fun i => x i - d i)) ↔
      ∀ a ∈ edges, -slack x a ≤ d a.head - d a.tail ∧
        d a.head - d a.tail ≤ slack x a := by
  constructor
  · rintro ⟨hp, hm⟩ a ha
    have p := hp a ha
    have m := hm a ha
    simp only [slack, shift] at p m ⊢
    omega
  · intro h
    constructor <;> intro a ha <;> have hh := h a ha <;>
      simp only [slack, shift] at hh ⊢ <;> omega

theorem two_sided_in_minimal {d : Time V}
    (hp : Feasible edges (shift x d)) (hm : Feasible edges (fun i => x i - d i)) :
    InMinimalFace edges x (shift x d) := by
  refine ⟨hp, ?_⟩
  intro a ha active
  have hh := (two_sided_iff edges x d).mp ⟨hp, hm⟩ a ha
  simp only [slack, shift] at hh active ⊢
  omega

/-- Feasible assignments form a lattice under coordinatewise min and max. -/
theorem feasible_lattice (hx : Feasible edges x) (hy : Feasible edges y) :
    Feasible edges (fun i => min (x i) (y i)) ∧
    Feasible edges (fun i => max (x i) (y i)) := by
  constructor <;> intro a ha <;> have h := hx a ha <;> have k := hy a ha <;>
    simp only [slack] at h k ⊢ <;> omega

private theorem flux_lattice (jobs : List (Arc V)) (x y : Time V) :
    flux jobs (fun i => min (x i) (y i)) + flux jobs (fun i => max (x i) (y i)) =
      flux jobs x + flux jobs y := by
  induction jobs with
  | nil => rfl
  | cons a rest ih =>
    have step :
        (a.weight : Int) * (min (x a.tail) (y a.tail) - min (x a.head) (y a.head)) +
        (a.weight : Int) * (max (x a.tail) (y a.tail) - max (x a.head) (y a.head)) =
        (a.weight : Int) * (x a.tail - x a.head) +
        (a.weight : Int) * (y a.tail - y a.head) := by
      rw [← Int.mul_add, ← Int.mul_add]
      congr 1
      omega
    simp only [flux]
    omega

theorem optimal_lattice (hx : Optimal jobs edges x) (hy : Optimal jobs edges y) :
    Optimal jobs edges (fun i => min (x i) (y i)) ∧
    Optimal jobs edges (fun i => max (x i) (y i)) := by
  obtain ⟨lo, hi⟩ := feasible_lattice hx.1 hy.1
  have hlo := hx.2 _ lo
  have hhi := hx.2 _ hi
  have heq := hy.2 _ hx.1
  have := flux_lattice jobs x y
  refine ⟨⟨lo, ?_⟩, ⟨hi, ?_⟩⟩ <;> intro z hz <;> have := hx.2 z hz <;> omega

end Faces

/-! ## Paths and attainable displacements

An arc of length h from u to v now expresses d(u) - d(v) ≤ h.
The reverse zero arc on every positive flow enforces complementarity.
Both parallel arcs and inactive inequalities are kept.
-/

abbrev Network (V : Type) := V → V → Int → Prop

def residual (edges : List (Arc V)) (x : Time V) : Network V :=
  fun i j h => ∃ a ∈ edges,
    (i = a.tail ∧ j = a.head ∧ h = slack x a) ∨
    (0 < a.weight ∧ i = a.head ∧ j = a.tail ∧ h = 0)

def Moves (G : Network V) (d : Time V) : Prop :=
  ∀ i j h, G i j h → d i - d j ≤ h

theorem residual_iff {edges : List (Arc V)} {x : Time V}
    (ht : TightSupport edges x) (d : Time V) :
    Moves (residual edges x) d ↔
      Feasible edges (shift x d) ∧ TightSupport edges (shift x d) := by
  constructor
  · intro hm
    have forward : ∀ a ∈ edges, d a.tail - d a.head ≤ slack x a :=
      fun a ha => hm _ _ _ ⟨a, ha, Or.inl ⟨rfl, rfl, rfl⟩⟩
    constructor
    · intro a ha
      have := forward a ha
      simp only [slack, shift] at this ⊢
      omega
    · intro a ha hw
      have rev : d a.head - d a.tail ≤ 0 :=
        hm _ _ _ ⟨a, ha, Or.inr ⟨hw, rfl, rfl, rfl⟩⟩
      have f := forward a ha
      have h := ht a ha hw
      simp only [slack, shift] at h f ⊢
      omega
  · rintro ⟨hf, hs⟩ _ _ _ ⟨a, ha, h⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hw, rfl, rfl, rfl⟩
    · have := hf a ha
      simp only [slack, shift] at this ⊢
      omega
    · have h1 := ht a ha hw
      have h2 := hs a ha hw
      simp only [slack, shift] at h1 h2
      omega

theorem optimal_shift_iff [DecidableEq V] {jobs edges : List (Arc V)} {x : Time V}
    (h : Balanced jobs edges) (hx : Feasible edges x) (ht : TightSupport edges x)
    (d : Time V) :
    Optimal jobs edges (shift x d) ↔ Moves (residual edges x) d := by
  rw [residual_iff ht]
  constructor
  · intro opt
    exact ⟨opt.1, (optimal_iff_tight h hx ht opt.1).mp opt⟩
  · rintro ⟨hy, hs⟩
    exact certified_optimal h hy hs

inductive Path (G : Network V) : V → V → Int → Prop where
  | nil (i) : Path G i i 0
  | cons {i j k h r} : G i j h → Path G j k r → Path G i k (h + r)

/-- A distance certificate consists of paths and lower bounds for all
competing paths. The diagonal is zero for nonnegative lengths. -/
structure Distances (G : Network V) (D : V → V → Int) : Prop where
  path : ∀ i j, Path G i j (D i j)
  shortest : ∀ i j h, Path G i j h → D i j ≤ h
  diag : ∀ i, D i i = 0

section Paths
variable {G : Network V} {D : V → V → Int} {d : Time V}

theorem path_bound (hm : Moves G d) {i j : V} {h : Int}
    (p : Path G i j h) : d i - d j ≤ h := by
  induction p with
  | nil => omega
  | cons edge _ ih =>
    have := hm _ _ _ edge
    omega

/-- Vertices mutually reachable along zero-length paths translate together.
This includes zero-flow arcs inside a tight strongly connected component. -/
theorem rigid_on_zero_cycle (hm : Moves G d) {i j : V}
    (p : Path G i j 0) (q : Path G j i 0) : d i = d j := by
  have := path_bound hm p
  have := path_bound hm q
  omega

theorem distance_to_target (hd : Distances G D) (t : V) :
    Moves G (fun i => D i t) := by
  intro i j h e
  have := hd.shortest i t _ (.cons e (hd.path j t))
  dsimp only
  omega

private theorem extend_path {i j k : V} {h r : Int}
    (p : Path G i j h) (e : G j k r) : Path G i k (h + r) := by
  induction p with
  | nil =>
    simpa using Path.cons e (Path.nil k)
  | cons edge _ ih =>
    rw [Int.add_assoc]
    exact .cons edge (ih e)

theorem distance_from_source (hd : Distances G D) (s : V) :
    Moves G (fun i => -D s i) := by
  intro i j h e
  have := hd.shortest s j _ (extend_path (hd.path s i) e)
  dsimp only
  omega

theorem anchored_bounds (hd : Distances G D) (hm : Moves G d)
    {a : V} (zero : d a = 0) (i : V) : -D a i ≤ d i ∧ d i ≤ D i a := by
  have := path_bound hm (hd.path i a)
  have := path_bound hm (hd.path a i)
  omega

/-- The extremes are attained simultaneously by two schedules. -/
theorem anchored_extremes (hd : Distances G D) (a : V) :
    (Moves G (fun i => -D a i) ∧ -D a a = 0) ∧
    (Moves G (fun i => D i a) ∧ D a a = 0) :=
  ⟨⟨distance_from_source hd a, by rw [hd.diag]; rfl⟩,
   ⟨distance_to_target hd a, hd.diag a⟩⟩

/-- Every integer between the two directed distance bounds is attainable.
The lower envelope of two distance potentials interpolates the requested
difference. Subtracting its value at the anchor fixes the time origin. -/
theorem difference_iff (hd : Distances G D) (a u v : V) (m : Int) :
    (∃ t : Time V, Moves G t ∧ t a = 0 ∧ t u - t v = m) ↔
      -D v u ≤ m ∧ m ≤ D u v := by
  constructor
  · rintro ⟨t, hm, _, eq⟩
    have := path_bound hm (hd.path u v)
    have := path_bound hm (hd.path v u)
    omega
  · rintro ⟨lo, hi⟩
    let p := fun i => min (D i v) (D i u + m)
    have hu : p u = m := by simp only [p, hd.diag]; omega
    have hv : p v = 0 := by simp only [p, hd.diag]; omega
    refine ⟨fun i => p i - p a, ?_, by dsimp only; omega, by dsimp only; omega⟩
    intro i j h e
    have du := distance_to_target hd u i j h e
    have dv := distance_to_target hd v i j h e
    dsimp only at du dv
    dsimp [p]
    omega

end Paths

/-- Sharp exposure bounds on the whole fixed-order optimal face.
Here s and f may be any two endpoints. Setting s to the anchor recovers
the possible absolute times of f. Extrema for distinct pairs are separate. -/
theorem duration_iff [DecidableEq V] {jobs edges : List (Arc V)}
    {x : Time V} {D : V → V → Int}
    (h : Balanced jobs edges) (hx : Feasible edges x) (ht : TightSupport edges x)
    (hd : Distances (residual edges x) D) (anchor s f : V) (m : Int) :
    (∃ d : Time V, Optimal jobs edges (shift x d) ∧ d anchor = 0 ∧
      shift x d f - shift x d s = m) ↔
      x f - x s - D s f ≤ m ∧ m ≤ x f - x s + D f s := by
  have range := difference_iff hd anchor f s (m - (x f - x s))
  constructor
  · rintro ⟨d, opt, zero, eq⟩
    have dm := (optimal_shift_iff h hx ht d).mp opt
    simp only [shift] at eq
    have := range.mp ⟨d, dm, zero, by omega⟩
    omega
  · intro limits
    obtain ⟨d, dm, zero, eq⟩ := range.mpr (by omega)
    refine ⟨d, (optimal_shift_iff h hx ht d).mpr dm, zero, ?_⟩
    simp only [shift]
    omega

section Components
variable {G : Network V} {jobs edges : List (Arc V)} {x : Time V}

/-- A successor-closed set in the zero-length subgraph can be delayed
by one second. A positive integer slack absorbs any other cut crossing. -/
theorem unit_cut (nonneg : ∀ i j h, G i j h → 0 ≤ h)
    (d : Time V) (unit : ∀ i, d i = 0 ∨ d i = 1)
    (closed : ∀ i j, G i j 0 → d i ≤ d j) : Moves G d := by
  intro i j h e
  have := nonneg i j h e
  by_cases hz : h = 0
  · subst h
    have := closed i j e
    omega
  · have := unit i
    have := unit j
    omega

/-- Every missing zero-length path has an integral separating potential.
Its one-set is the forward reachability set of the source. -/
theorem separate (nonneg : ∀ i j h, G i j h → 0 ≤ h) {u v : V}
    (missing : ¬ Path G u v 0) :
    ∃ d : Time V, Moves G d ∧ d u = 1 ∧ d v = 0 := by
  classical
  let d := fun i => if Path G u i 0 then (1 : Int) else 0
  refine ⟨d, unit_cut nonneg d ?_ ?_, by simp [d, Path.nil], by simp [d, missing]⟩
  · intro i
    by_cases h : Path G u i 0 <;> simp [d, h]
  · intro i j e
    by_cases h : Path G u i 0
    · have hj : Path G u j 0 := by simpa using extend_path h e
      simp [d, h, hj]
    · simp only [d, if_neg h]
      split <;> omega

/-- Two endpoints move together in every optimal assignment exactly when
they lie in the same zero-length strongly connected component. -/
theorem rigidity_iff [DecidableEq V] (h : Balanced jobs edges)
    (hx : Feasible edges x) (ht : TightSupport edges x) (u v : V) :
    (∀ d : Time V, Optimal jobs edges (shift x d) → d u = d v) ↔
      Path (residual edges x) u v 0 ∧ Path (residual edges x) v u 0 := by
  have nn : ∀ i j k, residual edges x i j k → 0 ≤ k := by
    rintro i j k ⟨a, ha, e⟩
    rcases e with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact hx a ha
    · omega
  constructor
  · intro same
    constructor <;> apply Classical.byContradiction <;> intro hn <;>
      obtain ⟨d, dm, h1, h0⟩ := separate nn hn <;>
      have := same d ((optimal_shift_iff h hx ht d).mpr dm) <;> omega
  · rintro ⟨p, q⟩ d opt
    exact rigid_on_zero_cycle ((optimal_shift_iff h hx ht d).mp opt) p q

/-- Relative-interior witness in scaled units. If ranks increase weakly
on tight arcs and their spread is below K, the displacement rank/K opens
exactly the tight arcs whose endpoints have different ranks. -/
theorem scaled_rank_slack (hx : Feasible edges x) {rank : Time V} {K : Int}
    (spread : ∀ i j, rank i - rank j < K)
    (ordered : ∀ a ∈ edges, slack x a = 0 → rank a.tail ≤ rank a.head)
    (a : Arc V) (ha : a ∈ edges) :
    let r := K * slack x a + rank a.head - rank a.tail
    0 ≤ r ∧ (r = 0 ↔ slack x a = 0 ∧ rank a.tail = rank a.head) := by
  dsimp only
  by_cases tight : slack x a = 0
  · have := ordered a ha tight
    rw [tight, Int.mul_zero]
    omega
  · have hk := spread a.tail a.tail
    have hs := spread a.tail a.head
    have := hx a ha
    have pos : 0 ≤ K * (slack x a - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at pos
    omega

end Components

/-! ## Exposure conservation

Project the start and finish nodes onto components. A cycle in this
projected graph transfers exposure between jobs without changing the
cycle total. A balanced union of cycles obeys the same identity.
-/

section Exposure
variable {W : Type}

def exposure (jobs : List (Arc V)) (x : Time V) : Int :=
  match jobs with
  | [] => 0
  | a :: rest => x a.tail - x a.head + exposure rest x

def projected (g : V → W) (jobs : List (Arc V)) : List (Arc W) :=
  jobs.map fun a => ⟨g a.tail, g a.head, 0, 1⟩

theorem exposure_change (g : V → W) (jobs : List (Arc V)) (x : Time V) (d : Time W) :
    exposure jobs (shift x (d ∘ g)) = exposure jobs x + flux (projected g jobs) d := by
  induction jobs with
  | nil => rfl
  | cons a rest ih =>
    rw [exposure, ih, exposure]
    simp only [projected, List.map_cons, flux, shift, Function.comp_apply,
      Int.ofNat_one, Int.one_mul]
    omega

/-- Apply separately to the jobs at each priority level. -/
theorem exposure_conserved [DecidableEq W] {g : V → W} {jobs : List (Arc V)}
    (h : Balanced (projected g jobs) []) (x : Time V) (d : Time W) :
    exposure jobs (shift x (d ∘ g)) = exposure jobs x := by
  rw [exposure_change, flux_eq_of_balance h]
  simp [flux]

/-- Follow observation edges in physical order, start to finish. -/
inductive Route (g : V → W) : List (Arc V) → W → W → Prop where
  | nil (i) : Route g [] i i
  | step (a : Arc V) {rest j} :
      Route g rest (g a.tail) j → Route g (a :: rest) (g a.head) j

theorem route_exposure {g : V → W} {jobs : List (Arc V)} {i j : W}
    (p : Route g jobs i j) (x : Time V) (d : Time W) :
    exposure jobs (shift x (d ∘ g)) - exposure jobs x = d j - d i := by
  induction p with
  | nil => simp [exposure]
  | step a _ ih =>
    simp only [exposure, shift, Function.comp_apply] at ih ⊢
    omega

theorem cycle_exposure {g : V → W} {jobs : List (Arc V)} {i : W}
    (p : Route g jobs i i) (x : Time V) (d : Time W) :
    exposure jobs (shift x (d ∘ g)) = exposure jobs x := by
  have := route_exposure p x d
  omega

end Exposure

/-! ## Pricing across choices of tasks and windows

The fixed-order proof above keeps the selected jobs. The following bound
allows a different chain for every target, subject to station capacities.
Gross rewards and bucket prices must use the same integer scale.
-/
namespace Pricing

variable {B T : Type}

def total {A : Type} (xs : List A) (f : A → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

private theorem total_le {A : Type} {xs : List A} {f g : A → Int}
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x rest ih =>
    exact Int.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

abbrev Prices (B : Type) := List (B × Nat)

def bill (prices : Prices B) (use : B → Int) : Int :=
  match prices with
  | [] => 0
  | (b, p) :: rest => (p : Int) * use b + bill rest use

private theorem bill_le (prices : Prices B) {u v : B → Int}
    (h : ∀ b, u b ≤ v b) : bill prices u ≤ bill prices v := by
  induction prices with
  | nil => exact Int.le_refl _
  | cons pair rest ih =>
    obtain ⟨b,p⟩ := pair
    have := Int.mul_nonneg (show 0 ≤ (p : Int) by omega)
      (show 0 ≤ v b - u b by have := h b; omega)
    rw [Int.mul_sub] at this
    simp only [bill]
    omega

private theorem bill_add (prices : Prices B) (u v : B → Int) :
    bill prices (fun i => u i + v i) = bill prices u + bill prices v := by
  induction prices with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨b,p⟩ := pair
    simp only [bill, Int.mul_add, ih]
    omega

theorem total_decomposition (prices : Prices B) (xs : List T)
    (reward : T → Int) (use : T → B → Int) :
    total xs reward = total xs (fun i => reward i - bill prices (use i)) +
      bill prices (fun b => total xs (fun i => use i b)) := by
  induction xs with
  | nil =>
    have hz : bill prices (fun _ => 0) = 0 := by
      induction prices with
      | nil => rfl
      | cons pair rest ih =>
        obtain ⟨b,p⟩ := pair
        simp [bill, ih]
    simp [total, hz]
  | cons i rest ih =>
    simp only [total]
    rw [bill_add prices (use i) (fun b => total rest (fun j => use j b))]
    omega

/-- Any prices are valid, even when the method selecting them stops early. -/
theorem lagrange_bound (prices : Prices B) (targets : List T)
    (reward ceiling : T → Int) (use : T → B → Int) (capacity : B → Int)
    (fits : ∀ b, total targets (fun i => use i b) ≤ capacity b)
    (upper : ∀ i ∈ targets, reward i - bill prices (use i) ≤ ceiling i) :
    total targets reward ≤ total targets ceiling + bill prices capacity := by
  rw [total_decomposition prices targets reward use]
  exact Int.add_le_add (total_le upper) (bill_le prices fits)

/-- Exact bucket labels are floor(time / 30). Occupancy is still counted
in seconds and may include a station's conversion interval. -/
structure Visit (B : Type) where
  start : Nat
  finish : Nat
  gross : Int
  use : B → Int

def net (prices : Prices B) (v : Visit B) : Int := v.gross - bill prices v.use

/-- Visits are stored most recent first. At a negative lookback horizon,
truncation to bucket zero leaves only the empty chain if all start buckets
strictly precede their finish buckets. -/
inductive Chain (ok : Visit B → Prop) (wait : Nat) : Nat → List (Visit B) → Prop where
  | empty (q) : Chain ok wait q []
  | skip {q xs} : Chain ok wait q xs → Chain ok wait (q + 1) xs
  | take (v : Visit B) {xs} : ok v → v.start < v.finish →
      Chain ok wait (v.start - wait) xs → Chain ok wait v.finish (v :: xs)

/-- A Bellman table can be checked by local inequalities. Grouping visits
with equal start and finish buckets by maximum net reward suffices. -/
structure Bellman (ok : Visit B → Prop) (wait : Nat)
    (prices : Prices B) (D : Nat → Int) : Prop where
  idle : ∀ q, 0 ≤ D q
  skip : ∀ q, D q ≤ D (q + 1)
  take : ∀ v, ok v → v.start < v.finish →
    net prices v + D (v.start - wait) ≤ D v.finish

variable {ok : Visit B → Prop} {wait q : Nat} {prices : Prices B} {D : Nat → Int}

theorem chain_bound (dp : Bellman ok wait prices D) {xs : List (Visit B)}
    (plan : Chain ok wait q xs) : total xs (net prices) ≤ D q := by
  induction plan with
  | empty q => exact dp.idle q
  | skip _ ih => exact Int.le_trans ih (dp.skip _)
  | take v valid earlier _ ih =>
    exact Int.le_trans (Int.add_le_add (Int.le_refl _) ih) (dp.take v valid earlier)

/-- Matching backpointers prove that the table values are attained. -/
theorem chain_attains
    (back : ∀ t, D t = 0 ∨ (∃ r, t = r + 1 ∧ D t = D r) ∨
      ∃ v, ok v ∧ v.start < v.finish ∧ t = v.finish ∧
        D t = net prices v + D (v.start - wait)) (t : Nat) :
    ∃ xs, Chain ok wait t xs ∧ total xs (net prices) = D t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases back t with zero | ⟨r, rfl, same⟩ | ⟨v, valid, earlier, rfl, eq⟩
    · exact ⟨[], .empty _, zero.symm⟩
    · obtain ⟨xs, chain, score⟩ := ih r (by omega)
      exact ⟨xs, .skip chain, score.trans same.symm⟩
    · obtain ⟨xs, chain, score⟩ := ih (v.start - wait) (by omega)
      exact ⟨v :: xs, .take v valid earlier chain, by rw [total, score, ← eq]⟩

/-- Compose the single-target recurrence and station-capacity bounds. -/
theorem schedule_upper_bound (targets : List T) (plans : T → List (Visit B))
    (allowed : T → Visit B → Prop) (prices : Prices B) (capacity : B → Int)
    (tables : T → Nat → Int) (wait horizon : Nat)
    (dp : ∀ i ∈ targets, Bellman (allowed i) wait prices (tables i))
    (legal : ∀ i ∈ targets, Chain (allowed i) wait horizon (plans i))
    (fits : ∀ b, total targets (fun i => total (plans i) (fun v => v.use b)) ≤ capacity b) :
    total targets (fun i => total (plans i) Visit.gross) ≤
      total targets (fun i => tables i horizon) + bill prices capacity := by
  apply lagrange_bound prices targets _ _ (fun i b => total (plans i) (fun v => v.use b))
    capacity fits
  intro i hi
  have h := total_decomposition prices (plans i) Visit.gross Visit.use
  have k := chain_bound (dp i hi) (legal i hi)
  change total (plans i) (fun v => v.gross - bill prices v.use) ≤ tables i horizon at k
  omega

theorem exposure_buckets {s e : Nat} (lo : s + 120 ≤ e) (hi : e ≤ s + 240) :
    4 ≤ e / 30 - s / 30 ∧ e / 30 - s / 30 ≤ 8 := by omega

theorem bucket_cooldown {e s : Nat} (h : e + 172800 ≤ s) :
    e / 30 + 5760 ≤ s / 30 := by omega

theorem cooldown_relaxation {e s : Nat} (h : e / 30 + 5760 ≤ s / 30) :
    e + 172800 ≤ s + 29 := by omega

/-- For fixed start and ending bucket, the net-reward slope at the
moving end is priority minus the price in the following bucket. -/
theorem best_endpoint (slope offset lo hi e : Int) (hl : lo ≤ e) (hu : e ≤ hi) :
    slope * e + offset ≤ slope * (if 0 ≤ slope then hi else lo) + offset := by
  split
  · rename_i hs
    have := Int.mul_nonneg hs (show 0 ≤ hi - e by omega)
    rw [Int.mul_sub] at this
    omega
  · rename_i hs
    have := Int.mul_nonneg (show 0 ≤ -slope by omega) (show 0 ≤ e - lo by omega)
    rw [Int.neg_mul, Int.mul_sub] at this
    omega

end Pricing

end Observation.Proofs

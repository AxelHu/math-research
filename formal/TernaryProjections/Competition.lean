import TernaryProjections.Quotients

/-!
# Second values for invariant quotient directions

The finite search in `Quotients` finds a minimum but can miss the next
plane. Add one extension to each member. See `avoid`, `second_scan`,
`comparison` and `cutoff` in the namespace `Orient.Competition`. The last
example shows why the enlargement matters even for four similarities.

All statements about the second value assume that the base is proper.
Ties are between distinct planes, not distinct certificates.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells
namespace Orient
open Orbit CompactTurn Cone

namespace Competition

/-! A finite list which still works after excluding any one kernel. -/

section Extension

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

private theorem extension_exists (V : Plane K) :
    ∃ Y : Plane K, V ≤ Y ∧ (invariant s V → invariant s Y) ∧
      ∀ U : Plane K, V < U → invariant s U → V < Y ∧ finrank ℝ Y ≤ finrank ℝ U := by
  let R := fun r => ∃ U : Plane K, V < U ∧ invariant s U ∧ finrank ℝ U = r
  by_cases ex : ∃ r, R r
  · obtain ⟨Y,lt,i,e⟩ := Nat.find_spec ex
    exact ⟨Y,lt.le,fun _ => i,fun U h u =>
      ⟨lt,e.trans_le (Nat.find_min' ex ⟨U,h,u,rfl⟩)⟩⟩
  exact ⟨V,le_rfl,id,fun U h i => (ex ⟨_,U,h,i,rfl⟩).elim⟩

/-- One invariant strict extension of minimal dimension, if possible.
Fix this choice using just the rotation data and the starting plane. -/
def extendOne (V : Plane K) : Plane K := Classical.choose (extension_exists s V)

variable [Nonempty A]

/-- The union is a set of planes. Two different word certificates decoding
to the same plane never count as two competitors. -/
def pool (T : Plane K) (n : ℕ) :=
  choices s c T n ∪ extendOne s '' choices s c T n

theorem pool_valid {n : ℕ} (h : V ∈ pool s c T n) : T ≤ V ∧ invariant s V := by
  rcases h with h|⟨W,a,rfl⟩
  · exact admissible s c T n h
  have b := admissible s c T n a
  have e := Classical.choose_spec (extension_exists s W)
  exact ⟨b.1.trans e.1,e.2.1 b.2⟩

theorem pool_finite [Finite A] (T : Plane K) (n : ℕ) : (pool s c T n).Finite :=
  (finite_choices s c T n).union ((finite_choices s c T n).image _)

theorem pool_size [Fintype A] (T : Plane K) (n : ℕ) :
    (pool s c T n).ncard ≤ 2 * Fintype.card A ^ (2 * n * budget T) := by
  rw [two_mul]
  exact (ncard_union_le _ _).trans (Nat.add_le_add (menu_size s c T n)
    ((ncard_image_le (finite_choices s c T n)).trans (menu_size s c T n)))

end Extension

section Alternatives

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem bill_anti (n : ℕ) (h : V ≤ W) : bill p s c n W ≤ bill p s c n V := by
  apply entropy_refinement p
  intro x y a
  rw [shadow_eq] at a ⊢
  exact fun z => h (a z)

/-- If a plane V does not belong to the list, the list contains two
distinct planes with no greater cost. -/
theorem dominates (positive : 0 < Natural.chi p s) {n : ℕ}
    (v : invariant s V) (tv : T ≤ V) (outside : V ∉ choices s c T n) :
    ∃ Y ∈ choices s c T n, Y < extendOne s Y ∧
      trial p s c T n Y ≤ trial p s c T n V ∧
      trial p s c T n (extendOne s Y) ≤ trial p s c T n V := by
  obtain ⟨Y,h,yv,e⟩ := choice_bill p s c (n := n) v tv
  have lt := lt_of_le_of_ne yv (fun eq => outside (eq ▸ h))
  have ext := Classical.choose_spec (extension_exists s Y)
  have bound : Y < extendOne s Y ∧ finrank ℝ (extendOne s Y) ≤ finrank ℝ V :=
    ext.2.2 V lt v
  refine ⟨Y,h,bound.1,?_,?_⟩
  · rw [trial,trial,e]
    exact add_le_add (sub_le_sub (Nat.cast_le.mpr (Submodule.finrank_mono yv)) le_rfl) le_rfl
  have low : bill p s c n (extendOne s Y) ≤ bill p s c n V :=
    (bill_anti s c p n ext.1).trans_eq e
  exact add_le_add (sub_le_sub (Nat.cast_le.mpr bound.2) le_rfl)
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right low (Nat.cast_nonneg n))
      positive.le)

theorem avoid (positive : 0 < Natural.chi p s) (n : ℕ)
    (v : invariant s V) (tv : T ≤ V) (different : V ≠ X) :
    ∃ Y ∈ pool s c T n, Y ≠ X ∧ trial p s c T n Y ≤ trial p s c T n V := by
  by_cases ok : V ∈ choices s c T n
  · exact ⟨V,Or.inl ok,different,le_rfl⟩
  obtain ⟨Y,h,lt,a,b⟩ := dominates s c p positive v tv ok
  by_cases eq : Y = X
  · subst X
    exact ⟨extendOne s Y,Or.inr (mem_image_of_mem _ h),lt.ne',b⟩
  exact ⟨Y,Or.inl h,eq,a⟩

end Alternatives

/-! ## Second values on distinct planes -/

def twoCosts {E : Type*} (B : Set E) (f : E → ℝ) : Set ℝ :=
  {z | ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ max (f x) (f y) = z}

theorem twoCosts_finite {E : Type*} {B : Set E} (f : E → ℝ) (h : B.Finite) :
    (twoCosts B f).Finite := by
  refine ((h.prod h).image fun u => max (f u.1) (f u.2)).subset ?_
  rintro _ ⟨x,a,y,b,_,rfl⟩
  exact ⟨(x,y),⟨a,b⟩,rfl⟩

section Race

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

def planes (T : Plane K) := {V : Plane K | T ≤ V ∧ invariant s V}

variable {s} in
theorem two_live (t : invariant s T) (proper : T ≠ ⊤) (f : Plane K → ℝ) :
    (twoCosts (planes s T) f).Nonempty :=
  ⟨_,T,⟨le_rfl,t⟩,⊤,⟨le_top,inv_top⟩,proper,rfl⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

/-- The finite answer counts tied planes separately. -/
def second (T : Plane K) (n : ℕ) :=
  sInf (twoCosts (pool s c T n) (trial p s c T n))

/-- In the limit we take an infimum, without assuming that a
second-best distinct plane is attained. -/
def barrier (T : Plane K) :=
  sInf (twoCosts (planes s T) (objective s c p T))

theorem reduce_two (positive : 0 < Natural.chi p s) (n : ℕ) {r : ℝ}
    (h : r ∈ twoCosts (planes s T) (trial p s c T n)) :
    ∃ a ∈ twoCosts (pool s c T n) (trial p s c T n), a ≤ r := by
  obtain ⟨V,⟨tv,v⟩,W,⟨tw,w⟩,ne,rfl⟩ := h
  obtain ⟨Y,y,hy,low⟩ := avoid s c p positive n v tv ne
  obtain ⟨Z,z,hz,high⟩ := avoid s c p positive n w tw hy.symm
  exact ⟨_,⟨Y,y,Z,z,hz.symm,rfl⟩,max_le_max low high⟩

theorem second_scan (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (n : ℕ) :
    IsLeast (twoCosts (pool s c T n) (trial p s c T n)) (second s c p T n) ∧
    IsLeast (twoCosts (planes s T) (trial p s c T n)) (second s c p T n) := by
  obtain ⟨_,r⟩ := two_live t proper (trial p s c T n)
  obtain ⟨a,y,_⟩ := reduce_two s c p positive n r
  obtain ⟨d,u,l⟩ := Set.exists_min_image _ id (twoCosts_finite _ (pool_finite s c T n)) ⟨a,y⟩
  have least : IsLeast (twoCosts (pool s c T n) (trial p s c T n)) d := ⟨u,fun z h => l z h⟩
  unfold second
  rw [least.csInf_eq]
  refine ⟨least,?_,?_⟩
  · obtain ⟨X,h,Y,g,ne,e⟩ := u
    exact ⟨X,pool_valid s c h,Y,pool_valid s c g,ne,e⟩
  intro z hz
  obtain ⟨b,v,le⟩ := reduce_two s c p positive n hz
  exact (least.2 v).trans le

variable {s c p} {D : ℝ}

theorem barrier_lower (t : invariant s T) (proper : T ≠ ⊤)
    (least : IsLeast (scores s c p T) D) : D ≤ barrier s c p T := by
  apply le_csInf (two_live t proper _)
  rintro _ ⟨X,⟨tx,x⟩,Y,_,_,rfl⟩
  exact le_max_of_le_left (least.2 ⟨X,tx,x,rfl⟩)

theorem barrier_member (least : IsLeast (scores s c p T) D)
    {a : ℝ} (h : a ∈ twoCosts (planes s T) (objective s c p T)) :
    barrier s c p T ≤ a := by
  refine csInf_le ⟨D,?_⟩ h
  rintro _ ⟨X,⟨tx,x⟩,Y,_,_,rfl⟩
  exact le_max_of_le_left (least.2 ⟨X,tx,x,rfl⟩)

theorem barrier_le (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) {n : ℕ} (hn : n ≠ 0) :
    barrier s c p T ≤ second s c p T n := by
  obtain ⟨X,⟨tx,x⟩,Y,⟨ty,y⟩,ne,e⟩ := (second_scan s c p positive t proper n).2.1
  have low := barrier_member least ⟨X,⟨tx,x⟩,Y,⟨ty,y⟩,ne,rfl⟩
  exact low.trans ((max_le_max (objective_le p s c positive T x hn)
    (objective_le p s c positive T y hn)).trans_eq e)

theorem second_limit (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) :
    Tendsto (second s c p T) atTop (𝓝 (barrier s c p T)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact hr.trans_le (barrier_le positive t proper least hn.ne')
  intro r hr
  obtain ⟨_,⟨X,⟨tx,x⟩,Y,⟨ty,y⟩,ne,rfl⟩,lt⟩ :=
    exists_lt_of_csInf_lt (two_live t proper (objective s c p T)) hr
  have limits := (trial_limit p s c T x).max (trial_limit p s c T y)
  filter_upwards [limits.eventually (gt_mem_nhds lt)] with n hn
  exact ((second_scan s c p positive t proper n).2.2
    ⟨X,⟨tx,x⟩,Y,⟨ty,y⟩,ne,rfl⟩).trans_lt hn

/-- The strict gap follows from submodularity in a finite-height lattice.
A unique minimum of an arbitrary function need not have this property. -/
theorem gap_iff (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) :
    D < barrier s c p T ↔ ∃! V, best p s c T D V := by
  constructor
  · intro gap
    obtain ⟨X,tx,x,e⟩ := least.1
    refine ⟨X,⟨tx,x,e⟩,?_⟩
    rintro Y ⟨ty,y,d⟩
    by_contra ne
    have b := barrier_member least ⟨X,⟨tx,x⟩,Y,⟨ty,y⟩,Ne.symm ne,rfl⟩
    change objective s c p T X = D at e
    rw [e,d,max_self] at b
    exact gap.not_ge b
  rintro ⟨X,_,only⟩
  obtain ⟨L,U,l,u,δ,pos,near⟩ := limit_gap positive least
  have lock : ∀ V ∈ planes s T, objective s c p T V < D + δ → V = X := by
    intro V v h
    obtain ⟨a,b⟩ := near V v.1 v.2 h
    exact le_antisymm (b.trans_eq (only U u)) ((only L l).symm.trans_le a)
  apply (lt_add_of_pos_right D pos).trans_le
  apply le_csInf (two_live t proper _)
  rintro _ ⟨V,v,W,w,ne,rfl⟩
  by_contra! h
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  exact ne ((lock V v a).trans (lock W w b).symm)

theorem difference_limit (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) :
    Tendsto (fun n => second s c p T n - optimum p s c T n)
      atTop (𝓝 (barrier s c p T - D)) :=
  (second_limit positive t proper least).sub (converge positive t least)

end Race

/-! ## A dimension bound for arbitrary directions -/

section Height

variable {E : Type*} [Lattice E] {D S : Set E} {g : E → ℝ} {a b : ℝ}

/-- At most one intersection is needed per available dimension, starting
with the given member. This keeps track of both ends of the rank interval. -/
private theorem from_member (rank : E → ℕ) (strict : StrictMono rank)
    (meet : ∀ V ∈ D, ∀ W ∈ D, V ⊓ W ∈ D)
    (join : ∀ V ∈ D, ∀ W ∈ D, V ⊔ W ∈ D)
    (submod : ∀ V ∈ D, ∀ W ∈ D, g (V ⊓ W) + g (V ⊔ W) ≤ g V + g W)
    (floor : ∀ V ∈ D, a ≤ g V) {X : E} (start : X ∈ S)
    (small : ∀ W ∈ S, W ∈ D ∧ g W ≤ b) (k : ℕ) (base : ∀ W ∈ D, k ≤ rank W) :
    ∃ Y ∈ D, IsGLB S Y ∧ g Y - a ≤ ((rank X : ℝ) - k + 1) * (b - a) := by
  have pos := sub_nonneg.mpr ((floor X (small X start).1).trans (small X start).2)
  let P := fun n : ℕ => ∃ Y ∈ D, rank Y = n ∧
      (∀ Z ∈ lowerBounds S, Z ≤ Y) ∧
      g Y - a ≤ ((rank X : ℝ) - n + 1) * (b - a)
  have existsP : ∃ n, P n := by
    refine ⟨rank X,X,(small X start).1,rfl,fun _ h => h start,?_⟩
    rw [sub_self,zero_add,one_mul]
    exact sub_le_sub (small X start).2 le_rfl
  obtain ⟨Y,y,r,lower,cost⟩ := Nat.find_spec existsP
  have lo : (k : ℝ) ≤ Nat.find existsP := Nat.cast_le.mpr ((base Y y).trans_eq r)
  refine ⟨Y,y,⟨?_,fun Z z => lower Z z⟩,
    cost.trans (mul_le_mul_of_nonneg_right (by linarith only [lo]) pos)⟩
  intro V v
  by_contra missing
  have drop : rank (Y ⊓ V) < Nat.find existsP :=
    (strict (show Y ⊓ V < Y from inf_lt_left.mpr missing)).trans_eq r
  apply Nat.find_min existsP drop
  refine ⟨Y ⊓ V,meet Y y V (small V v).1,rfl,fun Z z => le_inf (lower Z z) (z v),?_⟩
  have step : (rank (Y ⊓ V) : ℝ) + 1 ≤ Nat.find existsP := by exact_mod_cast drop
  have sub := submod Y y V (small V v).1
  have high := floor _ (join Y y V (small V v).1)
  nlinarith only [sub,high,cost,(small V v).2,mul_le_mul_of_nonneg_right step pos]

end Height

section Arbitrary

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {s c p} {n : ℕ}

theorem orbit_bounds (positive : 0 < Natural.chi p s) (c : A → Space K)
    (t : invariant s T) (n : ℕ) (hv : T ≤ V) :
    let m := optimum p s c T n
    let loss := average s (trial p s c T n) V - m
    ∃ Y ∈ planes s T, ∃ Z ∈ planes s T, Y ≤ V ∧ V ≤ Z ∧
      trial p s c T n Y - m ≤ ((finrank ℝ V : ℝ) - finrank ℝ T + 1) * loss ∧
      trial p s c T n Z - m ≤ ((finrank ℝ (Space K) : ℝ) - finrank ℝ V + 1) * loss := by
  let F := trial p s c T n
  let f := average s F
  let d := finrank ℝ (Space K)
  let r := fun W : Plane K => finrank ℝ W
  obtain ⟨_,_,_,_,least,_⟩ := selector p s c positive t n
  have bound : ∀ W ∈ Ici T, optimum p s c T n ≤ f W :=
    fun W w => least.2 ⟨W,w,rfl⟩
  have ok : ∀ W ∈ rotations s V, W ∈ Ici T ∧ f W ≤ f V := by
    rintro _ ⟨g,rfl⟩
    have keep : shiftPlane g.val T ≤ shiftPlane g.val V := Submodule.map_mono hv
    rw [shift_eq t g.property] at keep
    exact ⟨keep,(average_move F V g).le⟩
  have meet : ∀ X ∈ Ici T, ∀ Y ∈ Ici T, X ⊓ Y ∈ Ici T :=
    fun _ x _ y => le_inf (show T ≤ _ from x) (show T ≤ _ from y)
  have join : ∀ X ∈ Ici T, ∀ Y ∈ Ici T, X ⊔ Y ∈ Ici T :=
    fun X x _ _ => (show T ≤ X from x).trans le_sup_left
  have sub := average_submodular (trial_ready p s c T n)
    (trial_submodular p s c positive T n)
  obtain ⟨Y,y,gl,fl⟩ := from_member r
    (fun _ _ lt => Submodule.finrank_lt_finrank_of_lt lt) meet join
    (fun X _ W _ => sub X W) bound (unturned s V) ok (r T)
    (fun _ h => Submodule.finrank_mono h)
  let co := fun W : (Plane K)ᵒᵈ => d - r (OrderDual.ofDual W)
  have mono : StrictMono co := by
    intro X W h
    have h₁ := Submodule.finrank_lt_finrank_of_lt
      (show OrderDual.ofDual W < OrderDual.ofDual X from h)
    have h₂ := (OrderDual.ofDual X).finrank_le
    unfold co d r
    omega
  let D : Set (Plane K) := Ici T
  obtain ⟨Z,z,gu,fu⟩ := from_member (E := (Plane K)ᵒᵈ) (D := D)
    (S := rotations s V) (g := f) co mono join meet
    (fun X _ W _ => (add_comm _ _).trans_le (sub X W)) bound
    (unturned s V) ok 0 (fun _ _ => Nat.zero_le _)
  have i := fixed_below gl
  have j := fixed_above gu
  refine ⟨Y,⟨y,i⟩,Z,⟨z,j⟩,gl.1 (unturned s V),gu.1 (unturned s V),?_,?_⟩
  · rw [← average_fixed (trial p s c T n) i]
    exact fl
  · rw [← average_fixed (trial p s c T n) j]
    have h : (co (OrderDual.toDual V) : ℝ) = (d : ℝ) - r V := Nat.cast_sub V.finrank_le
    change f Z - optimum p s c T n ≤ ((d : ℝ) - r V + 1) * (f V - optimum p s c T n)
    rw [← h]
    rw [Nat.cast_zero,sub_zero] at fu
    exact fu

theorem exclude_bound (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (x : X ∈ planes s T)
    (win : trial p s c T n X = optimum p s c T n) (v : V ∈ planes s T) (ne : V ≠ X) :
    second s c p T n ≤ trial p s c T n V := by
  obtain ⟨_,_,_,_,low,_⟩ := selector p s c positive t n
  have hx := ((second_scan s c p positive t proper n).2.2
    ⟨X,x,V,v,ne.symm,rfl⟩)
  rw [win,max_eq_right (low.2 ⟨V,v.1,average_fixed _ v.2⟩)] at hx
  exact hx

/-- Missing part of a winner and adding directions to it have separate
costs. The excesses at the intersection and sum can be charged together. -/
theorem split_bound (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (x : X ∈ planes s T)
    (win : trial p s c T n X = optimum p s c T n) (hv : T ≤ V) :
    let excess := fun W => average s (trial p s c T n) W - optimum p s c T n
    let gap := second s c p T n - optimum p s c T n
    (¬ X ≤ V → gap ≤ ((finrank ℝ X : ℝ) - finrank ℝ T) * excess (V ⊓ X)) ∧
    (¬ V ≤ X → gap ≤ ((finrank ℝ (Space K) : ℝ) - finrank ℝ X) * excess (V ⊔ X)) ∧
    excess (V ⊓ X) + excess (V ⊔ X) ≤ excess V := by
  have hlow := le_inf hv x.1
  have hhigh : T ≤ V ⊔ X := hv.trans le_sup_left
  obtain ⟨_,_,_,_,minimum,_⟩ := selector p s c positive t n
  have pos : ∀ W, T ≤ W → 0 ≤ average s (trial p s c T n) W - optimum p s c T n :=
    fun W w => sub_nonneg.mpr (minimum.2 ⟨W,w,rfl⟩)
  refine ⟨fun missing => ?_,fun extra => ?_,?_⟩
  · obtain ⟨Y,y,_,_,hy,_,cost,_⟩ := orbit_bounds positive c t n hlow
    have lt : V ⊓ X < X := inf_lt_right.mpr missing
    have r : (finrank ℝ ↥(V ⊓ X) : ℝ) + 1 ≤ finrank ℝ X := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt lt
    exact (sub_le_sub (exclude_bound positive t proper x win y (hy.trans_lt lt).ne) le_rfl).trans
      (cost.trans (mul_le_mul_of_nonneg_right (by linarith only [r]) (pos _ hlow)))
  · obtain ⟨_,_,Z,z,_,hz,_,cost⟩ := orbit_bounds positive c t n hhigh
    have lt : X < V ⊔ X := right_lt_sup.mpr extra
    have r : (finrank ℝ X : ℝ) + 1 ≤ finrank ℝ ↥(V ⊔ X) := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt lt
    exact (sub_le_sub (exclude_bound positive t proper x win z (lt.trans_le hz).ne') le_rfl).trans
      (cost.trans (mul_le_mul_of_nonneg_right (by linarith only [r]) (pos _ hhigh)))
  have h := average_submodular (trial_ready p s c T n)
    (trial_submodular p s c positive T n) V X
  rw [average_fixed _ x.2,win] at h
  linarith only [h]

theorem robust (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (x : X ∈ planes s T)
    (win : trial p s c T n X = optimum p s c T n) (hv : T ≤ V) (ne : V ≠ X) :
    second s c p T n - optimum p s c T n ≤
      max ((finrank ℝ X : ℝ) - finrank ℝ T) ((finrank ℝ (Space K) : ℝ) - finrank ℝ X) *
        (average s (trial p s c T n) V - optimum p s c T n) := by
  obtain ⟨down,up,both⟩ := split_bound positive t proper x win hv
  obtain ⟨_,_,_,_,minimum,_⟩ := selector p s c positive t n
  have pos : ∀ W, T ≤ W → 0 ≤ average s (trial p s c T n) W - optimum p s c T n :=
    fun W w => sub_nonneg.mpr (minimum.2 ⟨W,w,rfl⟩)
  by_cases miss : X ≤ V
  · have extra : ¬ V ≤ X := fun h => ne (le_antisymm h miss)
    have eq := sup_eq_left.mpr miss
    have val := up extra
    rw [eq] at val
    exact val.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos V hv))
  have ok := pos (V ⊔ X) (hv.trans le_sup_left)
  have num : (0:ℝ) ≤ (finrank ℝ X : ℝ) - finrank ℝ T :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono x.1))
  exact (down miss).trans ((mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right ok).trans both) num).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pos V hv)))

end Arbitrary

/-! ## Certificates for exact recovery -/

section Identification

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {s c p} {n m : ℕ} {D : ℝ}

/-- A tie anywhere on the full space of test planes is detected by
two distinct invariant planes in the finite list. -/
theorem single_iff (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (x : X ∈ planes s T)
    (win : trial p s c T n X = optimum p s c T n) :
    optimum p s c T n < second s c p T n ↔
      ∀ V, T ≤ V → (average s (trial p s c T n) V = optimum p s c T n ↔ V = X) := by
  constructor
  · intro strict V v
    constructor
    · intro eq
      by_contra bad
      have h := robust positive t proper x win v bad
      rw [eq,sub_self,mul_zero] at h
      exact (sub_pos.mpr strict).not_ge h
    rintro rfl
    exact (average_fixed _ x.2).trans win
  intro unique
  by_contra! le
  obtain ⟨Y,hy,Z,hz,ne,e⟩ := (second_scan s c p positive t proper n).2.1
  obtain ⟨_,_,_,_,low,_⟩ := selector p s c positive t n
  have at_most : ∀ U ∈ planes s T, trial p s c T n U ≤ optimum p s c T n → U = X := by
    intro U u h
    apply (unique U u.1).mp
    exact le_antisymm ((average_fixed _ u.2).trans_le h) (low.2 ⟨U,u.1,rfl⟩)
  obtain ⟨a,b⟩ := max_le_iff.mp (e.trans_le le)
  exact ne ((at_most Y hy a).trans (at_most Z hz b).symm)

/-- Any invariant candidate strictly below the second limiting value at
one length already identifies the unique limiting and finite winner. -/
theorem certify (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) (hn : n ≠ 0)
    (x : X ∈ planes s T) (h : trial p s c T n X < barrier s c p T) :
    (∀ W, best p s c T D W ↔ W = X) ∧
      ∀ V, T ≤ V → (average s (trial p s c T n) V = optimum p s c T n ↔ V = X) := by
  have hx := (objective_le p s c positive T x.2 hn).trans_lt h
  have alone : ∀ W ∈ planes s T, objective s c p T W < barrier s c p T → W = X := by
    intro W w lt
    by_contra bad
    have b := barrier_member least ⟨W,w,X,x,bad,rfl⟩
    exact (max_lt lt hx).not_ge b
  have low := (least.2 ⟨X,x.1,x.2,rfl⟩).trans_lt hx
  have best_eq : ∀ W, best p s c T D W → W = X := by
    rintro W ⟨tw,w,e⟩
    exact alone W ⟨tw,w⟩ (e.trans_lt low)
  constructor
  · intro W
    refine ⟨best_eq W,?_⟩
    rintro rfl
    obtain ⟨Y,ty,y,e⟩ := least.1
    have opt : best p s c T D Y := ⟨ty,y,e⟩
    exact (best_eq Y opt) ▸ opt
  obtain ⟨Y,ty,y,e,b,_⟩ := selector p s c positive t n
  have lo := (b.2 ⟨X,x.1,average_fixed _ x.2⟩).trans_lt h
  have eq := alone Y ⟨ty,y⟩ ((objective_le p s c positive T y hn).trans_lt (e.trans_lt lo))
  rw [eq] at e
  exact (single_iff positive t proper x e).mp (lo.trans_le (barrier_le positive t proper least hn))

theorem barrier_formula (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) (N : ℕ) :
    IsGLB {z | ∃ n : ℕ, n ≠ 0 ∧ N ≤ n ∧ second s c p T n = z} (barrier s c p T) := by
  constructor
  · rintro _ ⟨n,h,_,rfl⟩
    exact barrier_le positive t proper least h
  intro z hz
  by_contra! lt
  obtain ⟨n,h,r,x⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop N).and ((second_limit positive t proper least).eventually
      (gt_mem_nhds lt)))).exists
  exact (show second s c p T n < z from x).not_ge (hz ⟨n,h.ne',r,rfl⟩)

theorem certified_iff (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) :
    (∃! X, best p s c T D X) ↔ ∃ n : ℕ, n ≠ 0 ∧ optimum p s c T n < barrier s c p T := by
  rw [← gap_iff positive t proper least]
  constructor
  · intro h
    obtain ⟨n,r,a⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((converge positive t least).eventually (gt_mem_nhds h))).exists
    exact ⟨n,r.ne',a⟩
  rintro ⟨n,r,a⟩
  exact (lower positive t least.2 r).trans_lt a

end Identification

section Timing

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {s c p} {m n N : ℕ} {D B : ℝ}

private theorem balance (positive : 0 < Natural.chi p s) (c : A → Space K)
    (T V : Plane K) (a : ℝ) (hn : n ≠ 0) :
    n * (trial p s c T n V - a) =
    n * ((finrank ℝ V : ℝ) - finrank ℝ T - a) + bill p s c n V / Natural.chi p s := by
  have rn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have rc := positive.ne'
  unfold trial
  field_simp
  ring

theorem weighted (positive : 0 < Natural.chi p s) (c : A → Space K)
    (T : Plane K) (v : invariant s V) (a : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((m+n : ℕ) : ℝ) * (trial p s c T (m+n) V - a) ≤
      m * (trial p s c T m V - a) + n * (trial p s c T n V - a) := by
  rw [balance positive c T V a (show m+n ≠ 0 by omega),
      balance positive c T V a hm,balance positive c T V a hn,Nat.cast_add]
  simp only [bill_invariant p s c v]
  have h := div_le_div_of_nonneg_right (CutOverlaps.subadditive (induced s c V) p m n) positive.le
  rw [add_div] at h
  linarith only [h]

/-- A positive remainder in [1,m] avoids any convention for zero-length entropy. -/
theorem remainder (positive : 0 < Natural.chi p s) (c : A → Space K)
    (T : Plane K) (x : invariant s X) (hm : m ≠ 0) (hn : n ≠ 0) :
    let a := trial p s c T m X
    ∃ r : ℕ, r ≠ 0 ∧ r ≤ m ∧
      n * (trial p s c T n X - a) ≤ r * (trial p s c T r X - a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ m
    · exact ⟨n,hn,h,le_rfl⟩
    have lt : n-m < n := by omega
    obtain ⟨r,u,v,w⟩ := ih (n-m) lt (by omega)
    refine ⟨r,u,v,?_⟩
    have step := weighted positive c T x (trial p s c T m X) hm
      (show n-m ≠ 0 by omega)
    rw [Nat.add_sub_of_le (le_of_not_ge h),sub_self,mul_zero,zero_add] at step
    exact step.trans w

/-- An external lower bound B for the second limiting value plus a
finite table gives a sufficient cutoff for exact recovery at every later
length. This does not compute the required lower bound from one block. -/
theorem cutoff (positive : 0 < Natural.chi p s) (t : invariant s T)
    (proper : T ≠ ⊤) (least : IsLeast (scores s c p T) D) (x : X ∈ planes s T)
    (bound : B ≤ barrier s c p T) (hm : m ≠ 0) (hN : N ≠ 0)
    (good : trial p s c T m X < B)
    (table : ∀ r : ℕ, r ≠ 0 → r ≤ m →
      r * (trial p s c T r X - trial p s c T m X) <
      N * (B - trial p s c T m X)) :
    (∀ W, best p s c T D W ↔ W = X) ∧
    ∀ n : ℕ, N ≤ n → ∀ V, T ≤ V →
      (average s (trial p s c T n) V = optimum p s c T n ↔ V = X) := by
  refine ⟨(certify positive t proper least hm x (good.trans_le bound)).1,?_⟩
  intro n hn
  have nz : n ≠ 0 := by omega
  obtain ⟨r,u,v,w⟩ := remainder positive c T x.2 hm nz
  have e := w.trans_lt ((table r u v).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sub_nonneg.mpr good.le)))
  have small := lt_of_mul_lt_mul_left e (Nat.cast_nonneg n)
  have finish : trial p s c T n X < B := by linarith only [small]
  exact (certify positive t proper least nz x (finish.trans_le bound)).2

end Timing

/-! ## A lower bound usable without an entropy-rate calculation -/

section RankFloor
variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {s c p}

theorem dimension_floor (positive : 0 < Natural.chi p s) (c : A → Space K)
    (T V : Plane K) (n : ℕ) :
    (finrank ℝ V : ℝ) - finrank ℝ T ≤ trial p s c T n V :=
  le_add_of_nonneg_right
    (div_nonneg (div_nonneg (entropy_nonneg p.law MeasurableSet.univ _ _)
      (Nat.cast_nonneg _)) positive.le)

theorem barrier_rank (positive : 0 < Natural.chi p s) (c : A → Space K)
    (t : invariant s T) (proper : T ≠ ⊤) {b : ℝ}
    (jump : ∀ W, T < W → invariant s W → b ≤ (finrank ℝ W : ℝ) - finrank ℝ T) :
    b ≤ barrier s c p T := by
  have lower : ∀ W ∈ planes s T, W ≠ T → b ≤ objective s c p T W := by
    intro W w ne
    apply (jump W (lt_of_le_of_ne w.1 (Ne.symm ne)) w.2).trans
    exact ge_of_tendsto (trial_limit p s c T w.2)
      (Eventually.of_forall (dimension_floor positive c T W))
  apply le_csInf (two_live t proper _)
  rintro _ ⟨V,v,W,w,ne,rfl⟩
  by_cases e : V = T
  · exact le_max_of_le_right (lower W w (fun h => ne (e.trans h.symm)))
  exact le_max_of_le_left (lower V v e)

theorem one_le_barrier (positive : 0 < Natural.chi p s) (c : A → Space K)
    (t : invariant s T) (proper : T ≠ ⊤) :
    1 ≤ barrier s c p T := by
  refine barrier_rank positive c t proper ?_
  intro W lt _
  have h : (finrank ℝ T : ℝ) + 1 ≤ finrank ℝ W := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt lt
  linarith only [h]

end RankFloor

/-! ## From the original system and source -/

section Statement

variable {K : Type*} [Fintype K] {A : Type*} {V W X T : Plane K}
    (s : A → RatioMark K) (c : A → Space K)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

structure Results (T : Plane K) (D : ℝ) : Prop where
  dimension : Ball.Hausdorff ((law s c p).map (perpendicular T)) D
  first : IsLeast (scores s c p T) D
  count : ∀ n, (pool s c T n).ncard ≤ 2 * Fintype.card A ^ (2 * n * budget T)
  scan : ∀ n, IsLeast (twoCosts (pool s c T n) (trial p s c T n)) (second s c p T n) ∧
    IsLeast (twoCosts (planes s T) (trial p s c T n)) (second s c p T n)
  limit : Tendsto (second s c p T) atTop (𝓝 (barrier s c p T))
  gap : Tendsto (fun n => second s c p T n - optimum p s c T n)
    atTop (𝓝 (barrier s c p T - D))
  nonnegative : 0 ≤ barrier s c p T - D
  positive_iff : 0 < barrier s c p T - D ↔ ∃! X, best p s c T D X
  criterion : (∃! X, best p s c T D X) ↔
    ∃ n : ℕ, n ≠ 0 ∧ optimum p s c T n < barrier s c p T
  robust : ∀ n : ℕ, ∀ X ∈ planes s T, trial p s c T n X = optimum p s c T n →
    ∀ V, T ≤ V → V ≠ X → second s c p T n - optimum p s c T n ≤
      max ((finrank ℝ X : ℝ) - finrank ℝ T) ((finrank ℝ (Space K) : ℝ) - finrank ℝ X) *
        (average s (trial p s c T n) V - optimum p s c T n)
  identify : ∀ n : ℕ, n ≠ 0 → ∀ X ∈ planes s T, trial p s c T n X < barrier s c p T →
    (∀ W, best p s c T D W ↔ W = X) ∧
      ∀ V, T ≤ V → (average s (trial p s c T n) V = optimum p s c T n ↔ V = X)

theorem comparison (ρ : A → ℝ) (U : A → Module.End ℝ (Space K))
    (b : A → Space K) (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1)
    (iso : ∀ i x, ‖U i x‖ = ‖x‖) (hp : p.Positive)
    (span : affineSpan ℝ (Set.range (coding (RatioMark.maps ρ U pos small iso) b)) = ⊤) :
    let marks := RatioMark.maps ρ U pos small iso
    Report marks b p ∧ fibres marks b p ∧
    ∀ T, invariant marks T → T ≠ ⊤ → Results marks b p T (projected marks b p T) := by
  obtain ⟨h,f,all⟩ := spanning_formula pos small iso p hp b span
  refine ⟨h,f,fun T t proper => ?_⟩
  have least := all T t
  exact ⟨h.quotient T t,least,pool_size _ b T,second_scan _ b p h.positive t proper,
    second_limit h.positive t proper least,difference_limit h.positive t proper least,
    sub_nonneg.mpr (barrier_lower t proper least),
    sub_pos.trans (gap_iff h.positive t proper least),
    certified_iff h.positive t proper least,
    fun _ _ x win _ v ne => robust h.positive t proper x win v ne,
    fun _ hn _ x => certify h.positive t proper least hn x⟩

end Statement

/-! ## A spanning example where the original list misses second place -/

namespace Corners

open Dyadic

/-- Four corners with distinct ratios 1/8, 1/9, 1/10, 1/11. -/
def digit (a : Digit) := (a 0).val + 2 * (a 1).val

def ratio (a : Digit) : ℝ := 1 / (8 + (digit a : ℝ))

theorem pos (a : Digit) : 0 < ratio a := by unfold ratio; positivity

theorem small (a : Digit) : ratio a < 1 := by
  unfold ratio
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 8 + (digit a : ℝ))]
  linarith only [Nat.cast_nonneg (α := ℝ) (digit a)]

theorem inj : Function.Injective ratio := by
  intro a b e
  have eq : digit a = digit b := by simpa [ratio,one_div] using e
  unfold digit at eq
  have x : (a 0).val < 2 := (a 0).isLt
  have y : (b 0).val < 2 := (b 0).isLt
  funext i
  apply Fin.ext
  fin_cases i
  · change (a 0).val = (b 0).val
    omega
  change (a 1).val = (b 1).val
  omega

def system : Digit → RatioMark Bit :=
  RatioMark.maps ratio (fun _ => 1) pos small (by intros; rfl)

def shiftVec (a : Digit) : E := corner a - ratio a • corner a

theorem invariant_all (V : AxisLine) : invariant system V := by
  intro a x hx
  have e : (system a).unitaryPart x = x :=
    smul_right_injective E (system a).pos.ne' ((system a).act_unitary x).symm
  exact e.symm ▸ hx

theorem speed : 3 ≤ Natural.chi source system := by
  let f := fun a => CutOverlaps.bits (ratio a)
  have point : ∀ a, 3 ≤ f a := by
    intro a
    have h : ratio a ≤ 1 / 2^3 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith only [Nat.cast_nonneg (α := ℝ) (digit a)])
    have h' : CutOverlaps.bits (1/2^3) ≤ f a :=
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (pos a) h)) log_two_pos.le
    rw [CutOverlaps.bits,one_div,Real.log_inv,neg_neg,Real.log_pow] at h'
    rw [mul_div_cancel_right₀ _ log_two_pos.ne'] at h'
    norm_num at h'
    exact h'
  have meas : Measurable (fun x : Path Digit => f (x 0)) :=
    (measurable_of_finite f).comp (measurable_pi_apply (0:ℤ))
  obtain ⟨C,hC⟩ := (finite_range (fun a => ‖f a‖)).bddAbove
  have integ : Integrable (fun x : Path Digit => f (x 0)) source.law :=
    Integrable.of_bound meas.aestronglyMeasurable C
      (Eventually.of_forall fun x => hC (mem_range_self _))
  have h := integral_mono (integrable_const (3:ℝ)) integ (fun x => point (x 0))
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem data : Report system shiftVec source :=
  (general (ρ := ratio) (U := fun _ => (1 : Module.End ℝ E)) pos small
    (by intros; rfl) source Dyadic.positive shiftVec).1

theorem fixed_points (a : Digit) : corner a ∈ range (coding system shiftVec) := by
  let x : Path Digit := fun _ => a
  let f := Affine.letter (RatioMark.linear system) shiftVec
  have h : f a (corner a) = corner a := sub_add_cancel _ _
  have e (n : ℕ) : multiply f n x (corner a) = corner a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change multiply f n x (f a (corner a)) = _
      rw [h,ih]
  exact ⟨x,tendsto_nhds_unique (data.tends x (corner a))
    (tendsto_const_nhds.congr fun n => (e n).symm)⟩

theorem corner_span {S₀ : Set E} (h : ∀ a, corner a ∈ S₀) :
    affineSpan ℝ S₀ = ⊤ := by
  let S := affineSpan ℝ S₀
  have mem (a : Digit) : corner a ∈ S := subset_affineSpan ℝ _ (h a)
  have zero : (0:E) ∈ S := by
    have e : corner (fun _ => 0) = 0 := by
      ext i
      change (((0:Bit):ℕ):ℝ) = 0
      norm_num
    exact e ▸ mem (fun _ => 0)
  have dm (a : Digit) : corner a ∈ S.direction := by
    have p := AffineSubspace.vsub_mem_direction (mem a) zero
    simpa only [vsub_eq_sub,sub_zero] using p
  apply top_unique
  intro z _
  have h : z ∈ S.direction := by
    have e : z = z 0 • corner ![1,0] + z 1 • corner ![0,1] := by
      ext i
      change z i = z 0 * ((![1,0] : Digit) i : ℝ) + z 1 * ((![0,1] : Digit) i : ℝ)
      fin_cases i <;> norm_num [Bit] <;> rfl
    rw [e]
    exact S.direction.add_mem (S.direction.smul_mem _ (dm _)) (S.direction.smul_mem _ (dm _))
  simpa only [vadd_eq_add,add_zero] using AffineSubspace.vadd_mem_of_mem_direction h zero

theorem spanning : affineSpan ℝ (range (coding system shiftVec)) = ⊤ :=
  corner_span fixed_points

theorem full_range {x y : Path Digit} {V : AxisLine} (ne : x 0 ≠ y 0)
    (includeAll : ∀ z, diff system shiftVec 1 x y z ∈ V) : V = ⊤ := by
  have hn : ratio (x 0) - ratio (y 0) ≠ 0 := sub_ne_zero.mpr (inj.ne ne)
  apply top_unique
  intro z _
  have e : (ratio (x 0) - ratio (y 0)) • z =
      diff system shiftVec 1 x y z - diff system shiftVec 1 x y 0 := by
    change _ = (shiftVec (x 0) + ratio (x 0) • z - (shiftVec (y 0) + ratio (y 0) • z)) -
      (shiftVec (x 0) + ratio (x 0) • (0:E) - (shiftVec (y 0) + ratio (y 0) • (0:E)))
    rw [smul_zero,smul_zero,sub_smul]
    abel
  have w := V.smul_mem (ratio (x 0) - ratio (y 0))⁻¹
    (V.sub_mem (includeAll z) (includeAll 0))
  rwa [← e,inv_smul_smul₀ hn] at w

theorem original (V : AxisLine) (h : V ∈ choices system shiftVec ⊥ 1) : V = ⊥ ∨ V = ⊤ := by
  obtain ⟨P,rfl⟩ := h
  by_cases big : ∃ x y, P x y ∧ (extend x) 0 ≠ (extend y) 0
  · obtain ⟨x,y,p,ne⟩ := big
    refine Or.inr (full_range ne fun z => unit system _ ?_)
    exact (show Submodule.span ℝ _ ≤ decode system shiftVec ⊥ 1 P from le_sup_right)
      (Submodule.subset_span ⟨x,y,p,z,rfl⟩)
  refine Or.inl (bot_unique (close_le system _ inv_bot ?_))
  rw [decode,bot_sup_eq,Submodule.span_le]
  rintro _ ⟨x,y,p,z,rfl⟩
  have e : (extend x) 0 = (extend y) 0 := by
    by_contra ne
    exact big ⟨x,y,p,ne⟩
  change shiftVec ((extend x) 0) + ratio ((extend x) 0) • z -
    (shiftVec ((extend y) 0) + ratio ((extend y) 0) • z) ∈ (⊥ : AxisLine)
  rw [e,sub_self]
  exact Submodule.zero_mem _

theorem reading {V : AxisLine} (proper : V ≠ ⊤) : bill source system shiftVec 1 V = 2 := by
  have e : shadow system shiftVec 1 V = productLabel (induced Dyadic.marks Dyadic.offsets ⊥) 1 := by
    apply Cells.ext
    intro x
    ext y
    rw [shadow_eq,full_cell]
    constructor
    · intro h
      have e : y 0 = x 0 := by
        by_contra ne
        exact proper (full_range ne h)
      change block 0 1 y = block 0 1 x
      funext i
      fin_cases i
      simpa [MobiusOverlaps.Cuts.block] using e
    intro h
    change block 0 1 y = block 0 1 x at h
    intro z
    rw [multiply_depends _ 1 h,sub_self]
    exact Submodule.zero_mem _
  rw [bill,e,base_entropy]
  norm_num

private theorem nontrivial : (⊥ : AxisLine) ≠ ⊤ := by
  intro e
  have r := congrArg (fun V : AxisLine => finrank ℝ V) e
  simp [Space,Bit] at r

private theorem top_rank : (finrank ℝ (⊤ : AxisLine) : ℝ) = 2 := by
  simp [Space,Bit]

theorem first_list : choices system shiftVec ⊥ 1 = {⊥,⊤} := by
  apply le_antisymm
  · intro V v
    exact original V v
  have at_zero (a : Digit) : extend (fun _ : Fin 1 => a) 0 = a := by
    have e := congrFun (read_extend (fun _ : Fin 1 => a)) (0 : Fin 1)
    simpa [MobiusOverlaps.Cuts.block] using e
  rintro V (h|h)
  · subst V
    refine ⟨fun _ _ => False,bot_unique (close_le system _ inv_bot ?_)⟩
    rw [decode,bot_sup_eq,Submodule.span_le]
    rintro _ ⟨_,_,h,_⟩
    exact h.elim
  have eq : V = ⊤ := h
  subst V
  let x : Word Digit 1 := fun _ _ => 0
  let y : Word Digit 1 := fun _ _ => 1
  have ne : extend x 0 ≠ extend y 0 := by
    unfold x y
    rw [at_zero,at_zero]
    intro e
    exact Fin.zero_ne_one (congrFun e 0)
  let P : Table Digit 1 := fun _ _ => True
  refine ⟨P,full_range ne fun z => unit system _ ?_⟩
  exact (show Submodule.span ℝ _ ≤ decode system shiftVec ⊥ 1 P from le_sup_right)
    (Submodule.subset_span ⟨x,y,trivial,z,rfl⟩)

/-- The original list has just the zero space and the whole plane.
Every line gives the true second value, strictly below two. -/
theorem missed :
    let f := trial source system shiftVec ⊥ 1
    let a := 2 / Natural.chi source system
    optimum source system shiftVec ⊥ 1 = a ∧
    second system shiftVec source ⊥ 1 = 1 + a ∧ 1 + a < 2 ∧
    (∀ V : AxisLine, finrank ℝ V = 1 → f V = 1 + a) ∧
    (∀ z ∈ twoCosts (choices system shiftVec ⊥ 1) f, 2 ≤ z) := by
  intro f a
  have small : a < 1 := (div_lt_iff₀ data.positive).mpr (by linarith only [speed])
  have none : f ⊥ = a := by
    unfold f a
    rw [trial,reading nontrivial,sub_self,zero_add,Nat.cast_one,div_one]
  have high : 2 ≤ f ⊤ := by
    have h := dimension_floor data.positive shiftVec (⊥ : AxisLine) ⊤ 1
    rwa [top_rank,finrank_bot,Nat.cast_zero,sub_zero] at h
  have proper (V : AxisLine) (h : V ≠ ⊤) :
      f V = (finrank ℝ V : ℝ) + a := by
    unfold f a
    rw [trial,reading h,finrank_bot,Nat.cast_zero,sub_zero,Nat.cast_one,div_one]
  have lines (V : AxisLine) (h : finrank ℝ V = 1) : f V = 1 + a := by
    have ne : V ≠ ⊤ := by
      rintro rfl
      have q := top_rank
      rw [h] at q
      norm_num at q
    rw [proper V ne,h,Nat.cast_one]
  have low (V : AxisLine) (h : V ≠ ⊥) : 1 + a ≤ f V := by
    by_cases e : V = ⊤
    · rw [e]
      linarith only [high,small]
    rw [proper V e]
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
    rw [finrank_bot] at lt
    exact add_le_add (by exact_mod_cast lt) le_rfl
  have min := finite_scan source system shiftVec data.positive inv_bot 1
  have least : IsLeast (f '' choices system shiftVec ⊥ 1) a := by
    rw [first_list]
    refine ⟨⟨⊥,Or.inl rfl,none⟩,?_⟩
    rintro _ ⟨V,h,rfl⟩
    rcases (show V = ⊥ ∨ V = ⊤ from h) with rfl|rfl
    · exact none.ge
    exact (le_of_lt (by linarith only [small] : a < 2)).trans high
  refine ⟨min.unique least,?_,by linarith only [small],lines,?_⟩
  · apply (second_scan system shiftVec source data.positive inv_bot nontrivial 1).2.unique
    obtain ⟨u,v,k,h⟩ := slope_rational 0
    have r : finrank ℝ (slope 0) = 1 := by rw [h,rank k]
    have ne : (⊥ : AxisLine) ≠ slope 0 := by
      intro eq
      rw [←eq,finrank_bot] at r
      contradiction
    refine ⟨⟨⊥,⟨le_rfl,inv_bot⟩,slope 0,⟨bot_le,invariant_all _⟩,ne,?_⟩,?_⟩
    · change max (f ⊥) (f (slope 0)) = _
      rw [none,lines _ r,max_eq_right (by linarith : a ≤ 1+a)]
    rintro _ ⟨V,_,W,_,vw,rfl⟩
    by_cases e : V = ⊥
    · exact le_max_of_le_right (low W (fun h => vw (e.trans h.symm)))
    exact le_max_of_le_left (low V e)
  rintro _ ⟨V,v,W,w,ne,rfl⟩
  rcases original V v with v|v
  · rcases original W w with w|w
    · exact (ne (v.trans w.symm)).elim
    exact le_max_of_le_right (w.symm ▸ high)
  exact le_max_of_le_left (v.symm ▸ high)

theorem always :
    (∀ W, best source system shiftVec ⊥ (projected system shiftVec source ⊥) W ↔ W = ⊥) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ V : AxisLine,
      (average system (trial source system shiftVec ⊥ n) V =
        optimum source system shiftVec ⊥ n ↔ V = ⊥) := by
  have a := (spanning_formula (ρ := ratio) (U := fun _ => (1 : Module.End ℝ E))
    pos small (by intros; rfl) source Dyadic.positive shiftVec spanning).2.2 ⊥ inv_bot
  have cheap : trial source system shiftVec ⊥ 1 ⊥ < 1 := by
    rw [trial,reading nontrivial,sub_self,zero_add,Nat.cast_one,div_one]
    exact (div_lt_iff₀ data.positive).mpr (by linarith only [speed])
  have h := cutoff data.positive inv_bot nontrivial a ⟨le_rfl,inv_bot⟩
    (one_le_barrier data.positive shiftVec inv_bot nontrivial) (by decide : 1 ≠ (0:ℕ))
    (by decide : 1 ≠ (0:ℕ)) cheap (by
      intro r hr h
      have e : r = 1 := by omega
      rw [e,sub_self,mul_zero,Nat.cast_one,one_mul]
      exact sub_pos.mpr cheap)
  exact ⟨h.1,fun n hn V => h.2 n hn V bot_le⟩

end Corners

end Competition
end Orient
end CutOverlaps.Dictionary.MetricCode
end

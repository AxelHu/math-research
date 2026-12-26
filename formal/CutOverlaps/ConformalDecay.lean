import CutOverlaps.ConformalNormal
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Thickening

/-! Inversion at x conjugates any map taking x to y to a similarity.
The similarity ratio is the reciprocal of the original scale at x.
This includes poles and both orientations on the compactification. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def turn (x : E) := inversion * translation (-x)

def inverted (x : E) : Option E → E
  | none => 0
  | some a => reciprocal (a-x)

theorem turn_point (x : E) : (turn x).act (some x) = none := by
  rw [turn,Lift.act_mul,translation_some,add_neg_cancel,inversion_zero]

theorem turn_weight (x : E) : (turn x).weight (some x) = 1/2 := by
  rw [turn,Lift.weight_mul,translation_some,add_neg_cancel]
  change 1 * flipWeight (some (0:E)) = _
  simp [flipWeight]

theorem turn_other {x : E} {a : Option E} (ne : a ≠ some x) :
    (turn x).act a = some (inverted x a) := by
  cases a with
  | none => rw [turn,Lift.act_mul,translation_none,inversion_none]; rfl
  | some a =>
    have sep := sub_ne_zero.mpr (mt (congrArg some) ne)
    rw [turn,Lift.act_mul,translation_some,←sub_eq_add_neg,inversion_some sep]
    rfl

theorem inverted_norm {x a : E} (ne : a ≠ x) :
    ‖inverted x (some a)‖ = (dist a x)⁻¹ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr dist_nonneg)).mp
  rw [inverted,reciprocal_square (sub_ne_zero.mpr ne),inv_pow,dist_eq_norm]

namespace Lift
variable (F : Lift E)

theorem at_infty (fix : F.act none = none) {u v : E}
    (eq : F.act (some u) = some v) : F.scale (some u) = F.weight none := by
  have h := F.rays (some u) none
  rw [fix,eq,pair_infty,pair_infty] at h
  have one : F.weight (some u) * F.weight none = 1 := by linarith only [h]
  exact inv_eq_of_mul_eq_one_right one

theorem similarity (fix : F.act none = none) {u v u' v' : E}
    (hu : F.act (some u) = some u') (hv : F.act (some v) = some v') :
    dist u' v' = F.weight none * dist u v := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (F.pos _).le dist_nonneg)).mp
  rw [F.distance hu hv,F.at_infty fix hu,F.at_infty fix hv,mul_pow,pow_two (F.weight none)]

theorem inversion_conjugate {x y : E} (xy : F.act (some x) = some y) :
    let G := turn y * F * (turn x)⁻¹
    G.act none = none ∧ G.weight none = F.weight (some x) := by
  let G := turn y * F * (turn x)⁻¹
  have same : G * turn x = turn y * F := inv_mul_cancel_right _ _
  have act := congrArg (fun H : Lift E => H.act (some x)) same
  have weight := congrArg (fun H : Lift E => H.weight (some x)) same
  dsimp only at act weight
  rw [G.act_mul (turn x),(turn y).act_mul F,turn_point,xy,turn_point] at act
  rw [G.weight_mul (turn x),(turn y).weight_mul F,turn_point,turn_weight,xy,turn_weight] at weight
  exact ⟨act,by linarith only [weight]⟩

theorem inverted_distance {x y : E} (xy : F.act (some x) = some y) {a b : Option E}
    (ha : a ≠ some x) (hb : b ≠ some x) :
    dist (inverted y (F.act a)) (inverted y (F.act b)) =
      F.weight (some x) * dist (inverted x a) (inverted x b) := by
  let G := turn y * F * (turn x)⁻¹
  have same : G * turn x = turn y * F := inv_mul_cancel_right _ _
  have move (p : Option E) (hp : p ≠ some x) :
      G.act (some (inverted x p)) = some (inverted y (F.act p)) := by
    have h := congrArg (fun H : Lift E => H.act p) same
    have ne : F.act p ≠ some y := xy ▸ F.act.injective.ne hp
    dsimp only at h
    rw [G.act_mul (turn x),(turn y).act_mul F,turn_other hp,turn_other ne] at h
    exact h
  obtain ⟨fix,weight⟩ := F.inversion_conjugate xy
  rw [G.similarity fix (move a ha) (move b hb)]
  exact congrArg (· * dist (inverted x a) (inverted x b)) weight

end Lift

end CutOverlaps.Lorentz
end

/-! A Euclidean collar provides explicit bounds for the diameter of the
complement in inverted coordinates. We use the point at infinity even if
the open domain is unbounded. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def outside (U : Set E) := (some '' U)ᶜ

def window (U : Set E) (x : E) := inverted x '' outside U

def width (U : Set E) (x : E) := Metric.diam (window U x)

structure Collar (I U : Set E) where
  a : E
  ext : a ∉ U
  δ : ℝ
  M : ℝ
  margin : 0 < δ
  radius : 0 < M
  far : ∀ x ∈ I, ∀ z ∉ U, δ ≤ dist z x
  near : ∀ x ∈ I, dist a x ≤ M
  length : ∀ x ∈ I, ∀ y ∈ I, dist x y ≤ M

variable {I U : Set E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem none_outside (U : Set E) : none ∈ outside U := by
  simp [outside]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem some_outside {a : E} : some a ∈ outside U ↔ a ∉ U := by
  simp [outside]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem outside_ne {a : Option E} (ha : a ∈ outside U) {x : E} (hx : x ∈ U) :
    a ≠ some x := fun e => ha ⟨x,hx,e.symm⟩

namespace Collar
variable (c : Collar I U) {x : E}
include c

omit [InnerProductSpace ℝ E] in
theorem sub : I ⊆ U := by
  intro x hx
  by_contra h
  exact c.margin.not_ge (by simpa using c.far x hx x h)

theorem window_norm (hx : x ∈ I) {y : E} (hy : y ∈ window U x) :
    ‖y‖ ≤ c.δ⁻¹ := by
  obtain ⟨p,hp,rfl⟩ := hy
  cases p with
  | none => exact ((norm_zero (E := E)).trans_le (inv_nonneg.mpr c.margin.le))
  | some z =>
    have hz := some_outside.mp hp
    have sep := c.far x hx z hz
    rw [inverted_norm (dist_pos.mp (c.margin.trans_le sep))]
    exact inv_anti₀ c.margin sep

theorem window_bound (hx : x ∈ I) :
    ∀ y ∈ window U x, ∀ z ∈ window U x, dist y z ≤ 2*c.δ⁻¹ := by
  intro y hy z hz
  rw [two_mul]
  exact (dist_le_norm_add_norm _ _).trans
    (add_le_add (c.window_norm hx hy) (c.window_norm hx hz))

theorem bounded (hx : x ∈ I) : Bornology.IsBounded (window U x) :=
  Metric.isBounded_iff.mpr ⟨_,c.window_bound hx⟩

theorem width_upper (hx : x ∈ I) : width U x ≤ 2*c.δ⁻¹ :=
  Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two (inv_nonneg.mpr c.margin.le))
    (c.window_bound hx)

theorem width_lower (hx : x ∈ I) : c.M⁻¹ ≤ width U x := by
  have pos := c.margin.trans_le (c.far x hx c.a c.ext)
  have h : dist (inverted x (some c.a)) 0 ≤ width U x :=
    Metric.dist_le_diam_of_mem (c.bounded hx) ⟨_,some_outside.mpr c.ext,rfl⟩
      ⟨none,none_outside U,rfl⟩
  rw [dist_zero_right,inverted_norm (dist_pos.mp pos)] at h
  exact (inv_anti₀ pos (c.near _ hx)).trans h

end Collar

end CutOverlaps.Lorentz
end

/-! Shrink each exterior point radially towards the chosen centre.
The movement leaves it outside the inner core, so in the inverted
coordinates a fixed expansion fits in the larger window. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reciprocal_div {b : ℝ} (pos : 0 < b) (v : E) :
    reciprocal (b⁻¹ • v) = b • reciprocal v := by
  rw [reciprocal,reciprocal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
    mul_pow,inv_pow,mul_inv,inv_inv,smul_smul,smul_smul]
  congr 1
  field_simp

namespace Collar

variable {I U : Set E} (c : Collar I U) {y : E}

def expansion := 1 + c.δ / (2 * c.M)

def ratio := c.expansion⁻¹

omit [InnerProductSpace ℝ E] in
theorem gt : 1 < c.expansion :=
  lt_add_of_pos_right _ (div_pos c.margin (mul_pos zero_lt_two c.radius))

omit [InnerProductSpace ℝ E] in
theorem pos : 0 < c.expansion := one_pos.trans c.gt

omit [InnerProductSpace ℝ E] in
theorem ratio_pos : 0 < c.ratio := inv_pos.mpr c.pos

omit [InnerProductSpace ℝ E] in
theorem ratio_lt : c.ratio < 1 := inv_lt_one_of_one_lt₀ c.gt

omit [InnerProductSpace ℝ E] in
theorem small : (c.expansion - 1) * c.M < c.δ := by
  rw [expansion,add_sub_cancel_left]
  have m := c.radius
  field_simp
  linarith only [c.margin]

theorem shifted (hy : y ∈ I) {v : E} (hv : y + v ∈ I) :
    y + c.expansion • v ∈ U := by
  have h := c.length _ hv _ hy
  rw [dist_eq_norm,add_sub_cancel_left] at h
  by_contra he
  have d := c.far _ hv _ he
  rw [dist_eq_norm,add_sub_add_left_eq_sub,show c.expansion • v - v =
    (c.expansion - 1) • v by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr c.gt.le)] at d
  exact c.small.not_ge (d.trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr c.gt.le)))

theorem radial (hy : y ∈ I) {z : E} (hz : z ∈ window U y) :
    c.expansion • z ∈ window I y := by
  obtain ⟨p,hp,rfl⟩ := hz
  cases p with
  | none => exact ⟨none,none_outside I,(smul_zero c.expansion).symm⟩
  | some a =>
    refine ⟨some (y + c.expansion⁻¹ • (a-y)),some_outside.mpr ?_,?_⟩
    · intro he
      have h := c.shifted hy he
      rw [smul_inv_smul₀ c.pos.ne',add_sub_cancel] at h
      exact some_outside.mp hp h
    · rw [inverted,add_sub_cancel_left,reciprocal_div c.pos]
      rfl

end Collar

end CutOverlaps.Lorentz
end

/-! The diameter of the inverted complement contracts, relative to the
point scale, without assuming a Euclidean contraction on each letter. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {I U : Set E}

def Lift.lands (F : Lift E) (U I : Set E) :=
  ∀ x ∈ U, ∃ y ∈ I, F.act (some x) = some y

namespace Lift
variable (F : Lift E)

theorem pull_outside (h : F.lands U I) {a : Option E} (ha : a ∈ outside I) :
    F.act.symm a ∈ outside U := by
  rintro ⟨z,hz,eq⟩
  obtain ⟨t,ht,act⟩ := h z hz
  rw [eq,Equiv.apply_symm_apply] at act
  exact outside_ne ha ht act

theorem pull_window (h : F.lands U I) {x y : E} (hx : x ∈ U)
    (xy : F.act (some x) = some y) (bound : Bornology.IsBounded (window U x))
    {z w : E} (hz : z ∈ window I y) (hw : w ∈ window I y) :
    dist z w ≤ F.weight (some x) * width U x := by
  obtain ⟨a,ha,rfl⟩ := hz
  obtain ⟨b,hb,rfl⟩ := hw
  have pa := F.pull_outside h ha
  have pb := F.pull_outside h hb
  have eq := F.inverted_distance xy (outside_ne pa hx) (outside_ne pb hx)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
  rw [eq]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem bound ⟨_,pa,rfl⟩ ⟨_,pb,rfl⟩) (F.pos _).le

end Lift

namespace Collar
variable (c : Collar I U) (F : Lift E)

theorem one_step (h : F.lands U I) {x y : E} (hx : x ∈ I)
    (hy : y ∈ I) (xy : F.act (some x) = some y) :
    F.scale (some x) * width U y ≤ c.ratio * width U x := by
  have bound : width U y ≤ c.ratio * (F.weight (some x) * width U x) := by
    have nn : 0 ≤ width U x := Metric.diam_nonneg
    apply Metric.diam_le_of_forall_dist_le
      (mul_nonneg c.ratio_pos.le (mul_nonneg (F.pos _).le nn))
    intro z hz w hw
    have D := F.pull_window h (c.sub hx) xy (c.bounded hx) (c.radial hy hz) (c.radial hy hw)
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg c.pos.le,←dist_eq_norm] at D
    exact (le_inv_mul_iff₀ c.pos).mpr D
  rw [Lift.scale,inv_mul_le_iff₀ (F.pos _),mul_left_comm]
  exact bound

end Collar

end CutOverlaps.Lorentz
end

/-! The actual derivative supremum on a compact invariant set. Its
value depends only on the restriction, even across different word
lengths. At a pole the dummy finite value is irrelevant since every
word maps the chosen compact set to finite points. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology
variable [FiniteDimensional ℝ E] {K : Set E}

def evaluate (X : Option E → Option E) (x : E) := (X (some x)).getD 0

def size (K : Set E) (X : Option E → Option E) :=
  sSup ((fun x => ‖fderiv ℝ (evaluate X) x‖) '' K)

namespace Lift

variable (F : Lift E) (inv : F.forward K)

include inv in
omit [FiniteDimensional ℝ E] in
theorem regular {x : E} (hx : x ∈ K) : F.den x ≠ 0 := by
  obtain ⟨y,_,eq⟩ := inv x hx
  exact F.den_nonzero.mpr (by rw [eq]; simp)

include inv in
theorem germ {x : E} (hx : x ∈ K) : evaluate F.act =ᶠ[𝓝 x] F.value := by
  filter_upwards [(F.den_smooth x).continuousAt.eventually_ne (F.regular inv hx)] with z hz
  rw [evaluate,F.finite hz]
  rfl

variable [Nontrivial E]

include inv in
theorem factor {x : E} (hx : x ∈ K) : ‖fderiv ℝ (evaluate F.act) x‖ = F.scale (some x) := by
  rw [(F.germ inv hx).fderiv_eq]
  exact F.derivative_norm (F.regular inv hx)

include inv in
theorem maximum (live : K.Nonempty) (compact : IsCompact K) :
    ∃ x ∈ K, size K F.act = F.scale (some x) := by
  have cont : ContinuousOn (fun x => F.scale (some x)) K :=
    fun x hx => (F.scale_cont (F.regular inv hx)).continuousWithinAt
  obtain ⟨x,hx,high⟩ := compact.exists_isMaxOn live cont
  refine ⟨x,hx,?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx,F.factor inv hx⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (F.factor inv hy).trans_le (high hy)

include inv in
theorem size_pos (live : K.Nonempty) (compact : IsCompact K) : 0 < size K F.act := by
  obtain ⟨x,_,eq⟩ := F.maximum inv live compact
  exact (F.scale_pos _).trans_eq eq.symm

include inv in
theorem size_eq (G : Lift E) (hg : G.forward K) (rich : Rich K)
    (eq : EqOn F.act G.act (sphere (hull K))) :
    size K F.act = size K G.act := by
  apply congrArg sSup
  refine Set.image_congr (fun x hx => ?_)
  rw [F.factor inv hx,G.factor hg hx]
  exact F.scale_eq G rich eq (in_hull hx)

end Lift

variable [Nontrivial E] {A : Type*} (f : A → Lift E) (inv : ∀ i, (f i).forward K)

include inv in
theorem word_size {n m : ℕ} (w : Fin n → A) (v : Fin m → A)
    (rich : Rich K) (same : restricted (K := K) f w = restricted (K := K) f v) :
    size K (full f w) = size K (full f v) :=
  (product f _).size_eq (product_forward f inv _) _ (product_forward f inv _) rich
    (fun _ hx => congrFun same ⟨_,hx⟩)

include inv in
theorem word_positive {n : ℕ} (w : Fin n → A) (live : K.Nonempty) (compact : IsCompact K) :
    0 < size K (full f w) :=
  (product f _).size_pos (product_forward f inv _) live compact

end CutOverlaps.Lorentz
end

/-! Choose a collar by puncturing the domain at a point off the core.
No regularity of the boundary, connectedness or boundedness is used. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {I Ω : Set E}

theorem collar_exists [Nontrivial E] (op : IsOpen Ω) (compact : IsCompact I)
    (sub : I ⊆ Ω) : ∃ U ⊆ Ω, Nonempty (Collar I U) := by
  obtain ⟨a,ha⟩ := (ne_univ_iff_exists_notMem I).mp compact.ne_univ
  let U := Ω ∩ {a}ᶜ
  have inner : I ⊆ U := by
    intro x hx
    exact ⟨sub hx,fun eq => ha ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  have openU : IsOpen U := op.inter isClosed_singleton.isOpen_compl
  obtain ⟨δ,hδ,thick⟩ := compact.exists_thickening_subset_open openU inner
  obtain ⟨M,hM⟩ := Metric.isBounded_iff.mp (compact.isBounded.insert a)
  refine ⟨U,inter_subset_left,⟨a,fun ha => ha.2 (mem_singleton a),δ,max M 1,hδ,
    one_pos.trans_le (le_max_right _ _),?_,?_,?_⟩⟩
  · intro x hx z hz
    exact le_of_not_gt fun h => hz (thick (Metric.mem_thickening_iff.mpr ⟨_,hx,h⟩))
  · intro x hx
    exact (hM (mem_insert _ _) (mem_insert_of_mem _ hx)).trans (le_max_left _ _)
  · intro x hx y hy
    exact (hM (mem_insert_of_mem _ hx) (mem_insert_of_mem _ hy)).trans (le_max_left _ _)

end CutOverlaps.Lorentz
end

/-! The relative contraction telescopes along a word. Uniform upper and
lower width bounds leave a single multiplicative constant. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Collar
variable {A : Type*} {I U : Set E} (c : Collar I U) (f : A → Lift E)
    (lands : ∀ i, (f i).lands U I)

def constant := c.M * (2*c.δ⁻¹)

omit [InnerProductSpace ℝ E] in
theorem constant_pos : 0 < c.constant :=
  mul_pos c.radius (mul_pos zero_lt_two (inv_pos.mpr c.margin))

include c lands

theorem acts (i : A) : (f i).forward I := fun x hx => lands i x (c.sub hx)

theorem telescope (w : List A) {x : E} (hx : x ∈ I) :
    ∃ y ∈ I, (product f w).act (some x) = some y ∧
      (product f w).scale (some x) * width U y ≤ c.ratio ^ w.length * width U x := by
  induction w with
  | nil =>
    refine ⟨x,hx,rfl,?_⟩
    change (1:ℝ)⁻¹ * _ ≤ _ ^ 0 * _
    rw [inv_one,pow_zero]
  | cons i w ih =>
    obtain ⟨z,hz,eq,bd⟩ := ih
    obtain ⟨y,hy,act⟩ := c.acts f lands i z hz
    refine ⟨y,hy,by rw [product,Lift.act_mul,eq,act],?_⟩
    rw [product,Lift.scale_mul,eq,List.length_cons,pow_succ']
    calc
      _ = (f i).scale (some z) * width U y * (product f w).scale (some x) := by ring
      _ ≤ c.ratio * width U z * (product f w).scale (some x) :=
        mul_le_mul_of_nonneg_right (c.one_step _ (lands i) hz hy act)
          ((product f w).scale_pos _).le
      _ = c.ratio * ((product f w).scale (some x) * width U z) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bd c.ratio_pos.le

theorem decay (w : List A) {x : E} (hx : x ∈ I) :
    (product f w).scale (some x) ≤ c.constant * c.ratio ^ w.length := by
  obtain ⟨y,hy,_,bd⟩ := c.telescope f lands w hx
  have h : (product f w).scale (some x) * c.M⁻¹ ≤ c.ratio ^ w.length * (2*c.δ⁻¹) :=
    (mul_le_mul_of_nonneg_left (c.width_lower hy) ((product f w).scale_pos _).le).trans
      (bd.trans (mul_le_mul_of_nonneg_left (c.width_upper hx) (pow_nonneg c.ratio_pos.le _)))
  rw [←div_eq_mul_inv,div_le_iff₀ c.radius] at h
  exact h.trans_eq (by rw [constant]; ring)

theorem shrink (w : List A) {x y x' y' : E} (hx : x ∈ I) (hy : y ∈ I)
    (ax : (product f w).act (some x) = some x') (ay : (product f w).act (some y) = some y') :
    dist x' y' ≤ c.constant * c.ratio ^ w.length * dist x y := by
  have nn := mul_nonneg c.constant_pos.le (pow_nonneg c.ratio_pos.le w.length)
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg nn dist_nonneg)).mp
  rw [(product f w).distance ax ay,mul_pow,pow_two (c.constant * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (c.decay f lands w hx) (c.decay f lands w hy)
    ((product f w).scale_pos _).le nn) (sq_nonneg _)

end Collar

end CutOverlaps.Lorentz
end

/-! Compact containment in the original domain, and a core that can
contain any prescribed compact subset. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : Type*} {Ω : Set E}

structure OpenFamily (Ω : Set E) (g : A → Option E → Option E) : Prop where
  op : IsOpen Ω
  live : Ω.Nonempty
  mob : ∀ i, Mobius (g i)
  finite : ∀ i x, x ∈ Ω → g i (some x) ≠ none
  compact : ∀ i, IsCompact (closure (evaluate (g i) '' Ω))
  inner : ∀ i, closure (evaluate (g i) '' Ω) ⊆ Ω

structure Core (Ω : Set E) (f : A → Lift E) where
  I : Set E
  U : Set E
  compact : IsCompact I
  live : I.Nonempty
  outer : U ⊆ Ω
  c : Collar I U
  lands : ∀ i, (f i).lands Ω I

theorem OpenFamily.core [Nontrivial E] [Finite A]
    {g : A → Option E → Option E} (family : OpenFamily Ω g)
    {J : Set E} (compactJ : IsCompact J) (inside : J ⊆ Ω) :
    ∃ f : A → Lift E, (∀ i, ⇑(f i).act = g i) ∧ ∃ q : Core Ω f, J ⊆ q.I := by
  obtain ⟨x,hx⟩ := family.live
  let I := insert x (J ∪ ⋃ i, closure (evaluate (g i) '' Ω))
  have comp : IsCompact I := (compactJ.union (isCompact_iUnion family.compact)).insert x
  have sub : I ⊆ Ω := insert_subset hx (union_subset inside (iUnion_subset family.inner))
  obtain ⟨U,hU,⟨c⟩⟩ := collar_exists family.op comp sub
  choose f acts using fun i => (family.mob i).lift
  have lands (i : A) : (f i).lands Ω I := by
    intro z hz
    refine ⟨evaluate (g i) z,mem_insert_of_mem _ (Or.inr
      (mem_iUnion.mpr ⟨i,subset_closure (mem_image_of_mem _ hz)⟩)),?_⟩
    rw [acts,evaluate]
    cases eq : g i (some z) with
    | none => exact (family.finite i z hz eq).elim
    | some t => rfl
  exact ⟨f,acts,⟨I,U,comp,⟨x,mem_insert _ _⟩,hU,c,lands⟩,
    fun _ hz => mem_insert_of_mem _ (Or.inl hz)⟩

namespace Core
variable {f : A → Lift E} (q : Core Ω f)

theorem inside : q.I ⊆ Ω := q.c.sub.trans q.outer

theorem inner (i : A) : (f i).lands q.U q.I := fun x hx => q.lands i x (q.outer hx)

theorem acts (i : A) : (f i).forward q.I := q.c.acts f q.inner i

include q in
theorem global (i : A) : (f i).forward Ω := by
  intro x hx
  obtain ⟨y,hy,e⟩ := q.lands i x hx
  exact ⟨y,q.inside hy,e⟩

theorem decay (w : List A) {x : E} (hx : x ∈ q.I) :
    (product f w).scale (some x) ≤ q.c.constant * q.c.ratio ^ w.length :=
  q.c.decay f q.inner w hx

end Core

end CutOverlaps.Lorentz
end

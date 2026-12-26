import CommonStates.Product
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A single state of the cut. The reference halves are independent. The actual conditional law uses one normalized density on their product. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Tile (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  left : Measure X
  right : Measure Y
  [left_prob : IsProbabilityMeasure left]
  [right_prob : IsProbabilityMeasure right]
  K : X × Y → ℝ≥0∞
  known : Measurable K
  unit : ∫⁻ z, K z ∂left.prod right = 1
  low : ∀ᵐ z ∂left.prod right, 1 / 4 ≤ K z

attribute [instance] Tile.left_prob Tile.right_prob

namespace Tile
variable (d : Tile X Y)

abbrev base := d.left.prod d.right

def joint := d.base.withDensity d.K

instance joint_prob : IsProbabilityMeasure d.joint where
  measure_univ := by rw [joint,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,d.unit]

def row (x : X) := ∫⁻ y, d.K (x,y) ∂d.right

def col (y : Y) := ∫⁻ x, d.K (x,y) ∂d.left

def independent (z : X × Y) := d.row z.1 * d.col z.2

theorem row_m : Measurable d.row := d.known.lintegral_prod_right'
theorem col_m : Measurable d.col := d.known.lintegral_prod_left'
theorem independent_m : Measurable d.independent :=
  (d.row_m.comp measurable_fst).mul (d.col_m.comp measurable_snd)

theorem row_total : ∫⁻ x, d.row x ∂d.left = 1 :=
  (lintegral_prod d.K d.known.aemeasurable).symm.trans d.unit

theorem col_total : ∫⁻ y, d.col y ∂d.right = 1 :=
  (lintegral_prod_symm d.K d.known.aemeasurable).symm.trans d.unit

theorem row_low : ∀ᵐ x ∂d.left, 1 / 4 ≤ d.row x := by
  filter_upwards [Measure.ae_ae_of_ae_prod d.low] with x hx
  simpa only [lintegral_const,measure_univ,mul_one,row] using lintegral_mono_ae hx

theorem col_low : ∀ᵐ y ∂d.right, 1 / 4 ≤ d.col y := by
  have sw : ∀ᵐ z ∂d.right.prod d.left, 1 / 4 ≤ d.K z.swap := by
    have h : ∀ᵐ z ∂(d.right.prod d.left).map Prod.swap, 1 / 4 ≤ d.K z := by
      rw [Measure.prod_swap]
      exact d.low
    exact ae_of_ae_map measurable_swap.aemeasurable h
  filter_upwards [Measure.ae_ae_of_ae_prod sw] with y hy
  simpa only [lintegral_const,measure_univ,mul_one,col] using lintegral_mono_ae hy

theorem finite : ∀ᵐ z ∂d.base, d.K z < ∞ :=
  ae_lt_top d.known (by rw [d.unit]; exact ENNReal.one_ne_top)

end Tile

end CutOverlaps.History.Tail
end

/-! Compute the two cut marginals by Fubini and obtain an equivalent product law with the quantitative lower bound needed at other cuts. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tile
variable (d : Tile X Y)

theorem first : d.joint.fst = d.left.withDensity d.row := by
  ext s hs
  have e : (Prod.fst : X × Y → X) ⁻¹' s = s ×ˢ univ := by ext; simp
  rw [Measure.fst_apply hs,joint,withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs,
    e,base,←Measure.prod_restrict,Measure.restrict_univ]
  exact lintegral_prod d.K d.known.aemeasurable

theorem second : d.joint.snd = d.right.withDensity d.col := by
  ext s hs
  have e : (Prod.snd : X × Y → Y) ⁻¹' s = univ ×ˢ s := by ext; simp
  rw [Measure.snd_apply hs,joint,withDensity_apply _ (measurable_snd hs),withDensity_apply _ hs,
    e,base,←Measure.prod_restrict,Measure.restrict_univ]
  exact lintegral_prod_symm d.K d.known.aemeasurable

theorem product : d.joint.fst.prod d.joint.snd = d.base.withDensity d.independent := by
  rw [d.first,d.second,prod_withDensity d.row_m d.col_m]
  rfl

theorem independent_total : ∫⁻ z, d.independent z ∂d.base = 1 := by
  have h := congrArg (fun μ : Measure (X × Y) => μ univ) d.product
  dsimp only at h
  rw [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h.symm

theorem independent_low : ∀ᵐ z ∂d.base, 1 / 16 ≤ d.independent z := by
  have left : ∀ᵐ z ∂d.base, 1 / 4 ≤ d.row z.1 :=
    Measure.quasiMeasurePreserving_fst.ae d.row_low
  have right : ∀ᵐ z ∂d.base, 1 / 4 ≤ d.col z.2 :=
    Measure.quasiMeasurePreserving_snd.ae d.col_low
  filter_upwards [left,right] with z a b
  have h : (1 : ℝ≥0∞) / 16 = 1 / 4 * (1 / 4) := by
    rw [one_div,one_div,←ENNReal.mul_inv] <;> norm_num
  rw [h]
  exact mul_le_mul' a b

theorem independent_finite : ∀ᵐ z ∂d.base, d.independent z < ∞ :=
  ae_lt_top d.independent_m (d.independent_total ▸ ENNReal.one_ne_top)

theorem reference_joint : d.base ≪ d.joint := by
  apply withDensity_absolutelyContinuous' d.known.aemeasurable
  filter_upwards [d.low] with z h
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1 / 4) h).ne'

theorem reference_product : d.base ≪ d.joint.fst.prod d.joint.snd := by
  rw [d.product]
  apply withDensity_absolutelyContinuous' d.independent_m.aemeasurable
  filter_upwards [d.independent_low] with z h
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1 / 16) h).ne'

theorem ac : d.joint ≪ d.joint.fst.prod d.joint.snd :=
  (withDensity_absolutelyContinuous _ _).trans d.reference_product

theorem overlap : d.joint.fst.prod d.joint.snd ≪ d.joint := by
  rw [d.product]
  exact (withDensity_absolutelyContinuous _ _).trans d.reference_joint

end Tile

end CutOverlaps.History.Tail
end

/-! We compute closure in the operator norm on real linear maps. Requiring both an isometry and its inverse to be limits gives a subgroup without choosing a topology instance on isometry equivalences. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev O (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E

def op : O E →* (E →L[ℝ] E) where
  toFun g := g.toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem act (g : O E) (x : E) : op g x = g x := rfl

theorem apply_mul (g h : O E) (x : E) : (g*h) x = g (h x) := rfl

def orient : O E →* ℝ where
  toFun g := LinearMap.det g.toLinearEquiv.toLinearMap
  map_one' := map_one (LinearMap.det (A := ℝ) (M := E))
  map_mul' g h := map_mul (LinearMap.det (A := ℝ) (M := E)) g.toLinearEquiv.toLinearMap
    h.toLinearEquiv.toLinearMap

theorem orient_eq (g : O E) : orient g = (op g).det := rfl

def approximants (H : Subgroup (O E)) := (H.toSubmonoid.map op).topologicalClosure

theorem approx_iff (H : Subgroup (O E)) (L : E →L[ℝ] E) :
    L ∈ approximants H ↔ L ∈ closure (op '' (H : Set (O E))) := by
  change L ∈ (↑(H.toSubmonoid.map op).topologicalClosure : Set (E →L[ℝ] E)) ↔ _
  rw [Submonoid.coe_topologicalClosure]
  rfl

def limits (H : Subgroup (O E)) : Subgroup (O E) where
  carrier := {g | op g ∈ approximants H ∧ op g⁻¹ ∈ approximants H}
  one_mem' := by simp only [mem_setOf_eq,inv_one,map_one,one_mem,and_self]
  mul_mem' := by
    intro a b ha hb
    simp only [mem_setOf_eq,mul_inv_rev,map_mul]
    exact ⟨mul_mem ha.1 hb.1,mul_mem hb.2 ha.2⟩
  inv_mem' := by
    intro a h
    simp only [mem_setOf_eq,inv_inv]
    exact ⟨h.2,h.1⟩

theorem include_limits (H : Subgroup (O E)) : H ≤ limits H := by
  intro g hg
  exact ⟨Submonoid.le_topologicalClosure _ ⟨g,hg,rfl⟩,
    Submonoid.le_topologicalClosure _ ⟨g⁻¹,H.inv_mem hg,rfl⟩⟩

theorem closed_limits (H : Subgroup (O E)) (f : ℝ → O E)
    (a : Continuous (fun t => op (f t))) (b : Continuous (fun t => op (f t)⁻¹)) :
    IsClosed {t | f t ∈ limits H} :=
  ((H.toSubmonoid.map op).isClosed_topologicalClosure.preimage a).inter
    ((H.toSubmonoid.map op).isClosed_topologicalClosure.preimage b)

end Rotations

end CutOverlaps.History.Tail
end

/-! Join countably many cut states. The only support data are the two measurable state readers on the reference marginals. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable [MeasurableSpace S]

structure Mixture (X Y S : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] where
  tile : S → Tile X Y
  π : S → ℝ
  positive : ∀ s, 0 < π s
  total : ∑' s, ENNReal.ofReal (π s) = 1
  L : X → S
  R : Y → S
  mL : Measurable L
  mR : Measurable R
  left : ∀ s, ∀ᵐ x ∂(tile s).left, L x = s
  right : ∀ s, ∀ᵐ y ∂(tile s).right, R y = s

namespace Mixture
variable (m : Mixture X Y S)

abbrev weight (s : S) := ENNReal.ofReal (m.π s)
def p := Measure.sum (fun s => m.weight s • (m.tile s).joint)
def q := m.p.fst.prod m.p.snd

def first (s : S) := m.L ⁻¹' {s}
def second (s : S) := m.R ⁻¹' {s}
def rect (s : S) := m.first s ×ˢ m.second s
def mismatch := {z : X × Y | m.L z.1 ≠ m.R z.2}

theorem live (s : S) : m.weight s ≠ 0 := (ENNReal.ofReal_pos.mpr (m.positive s)).ne'
theorem mass_eq (s : S) : (m.weight s).toReal = m.π s := ENNReal.toReal_ofReal (m.positive s).le

instance prob_p : IsProbabilityMeasure m.p where
  measure_univ := by
    rw [p,Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact m.total

instance prob_q : IsProbabilityMeasure m.q :=
  inferInstanceAs (IsProbabilityMeasure (m.p.fst.prod m.p.snd))

theorem supported (s : S) : ∀ᵐ z ∂(m.tile s).base, z ∈ m.rect s := by
  have l : ∀ᵐ z ∂(m.tile s).base, m.L z.1 = s := Measure.quasiMeasurePreserving_fst.ae (m.left s)
  have r : ∀ᵐ z ∂(m.tile s).base, m.R z.2 = s := Measure.quasiMeasurePreserving_snd.ae (m.right s)
  exact l.and r

theorem located (s : S) : ∀ᵐ z ∂(m.tile s).joint, z ∈ m.rect s :=
  (withDensity_absolutelyContinuous _ _).ae_le (m.supported s)

theorem restrict_single (s : S) {T : Set (X × Y)} (known : MeasurableSet T)
    (inside : m.rect s ⊆ T) (unique : ∀ i z, z ∈ m.rect i → z ∈ T → i = s) :
    m.p.restrict T = m.weight s • (m.tile s).joint := by
  ext W hW
  rw [p,Measure.restrict_sum _ known,Measure.sum_apply _ hW,
    tsum_eq_single s]
  · rw [Measure.restrict_smul,Measure.restrict_eq_self_of_ae_mem
      ((m.located s).mono fun _ hz => inside hz)]
  intro i ne
  have avoid : (m.tile i).joint T = 0 := by
    have h : ∀ᵐ z ∂(m.tile i).joint, z ∉ T :=
      (m.located i).mono fun z hz hi => ne (unique i z hz hi)
    simpa only [not_not] using ae_iff.mp h
  simp [Measure.restrict_smul,Measure.restrict_eq_zero.mpr avoid]

variable [MeasurableSingletonClass S]

theorem first_m (s : S) : MeasurableSet (m.first s) := m.mL (measurableSet_singleton s)
theorem second_m (s : S) : MeasurableSet (m.second s) := m.mR (measurableSet_singleton s)
theorem rect_m (s : S) : MeasurableSet (m.rect s) := (m.first_m s).prod (m.second_m s)

theorem p_rect (s : S) : m.p.restrict (m.rect s) = m.weight s • (m.tile s).joint := by
  exact m.restrict_single s (m.rect_m s) (Subset.refl _)
    (fun _ _ hi hs => (Eq.symm hi.1).trans hs.1)

end Mixture

end CutOverlaps.History.Tail
end

/-! Admissible normals are stable under one another's reflections. Only products of two hyperplane reflections are required in the generated rotation group. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mirror (v : E) : O E := (ℝ ∙ v)ᗮ.reflection

theorem mirror_one {v : E} (h : ‖v‖ = 1) (x : E) :
    mirror v x = x - (2 * ⟪v,x⟫) • v := by
  rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply]
  simp only [h,RCLike.ofReal_one,one_pow,div_one,two_smul,two_mul,add_smul]
  abel

theorem mirror_zero : mirror (0 : E) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  have h := reflection_sub (v := x) (w := x) rfl
  rw [sub_self] at h
  exact h

theorem mirror_inv (v : E) : (mirror v)⁻¹ = mirror v := reflection_inv

theorem mirror_twice (v : E) : mirror v * mirror v = 1 := reflection_mul_reflection _

theorem same_mirror {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (eq : U = V) : U.reflection = V.reflection := by
  subst V
  rfl

theorem mirror_scale {a : ℝ} (ha : a ≠ 0) (x : E) : mirror (a • x) = mirror x := by
  apply same_mirror
  rw [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]

theorem conjugate (g : O E) (v : E) : mirror (g v) = g * mirror v * g⁻¹ := by
  have h := reflection_map g (ℝ ∙ v)ᗮ
  refine Eq.trans ?_ h
  apply same_mirror
  rw [map_orthogonal_equiv,map_span,image_singleton]
  rfl

def normal (K : Subgroup (O E)) (e v : E) := mirror v * mirror e ∈ K

theorem normal_base (K : Subgroup (O E)) (e : E) : normal K e e := by
  rw [normal,mirror_twice]
  exact one_mem _

variable {K : Subgroup (O E)} {e v w : E}

theorem normal.scale (h : normal K e v) {a : ℝ} (ha : a ≠ 0) : normal K e (a • v) := by
  rwa [normal,mirror_scale ha]

theorem normal.two (h : normal K e v) (g : normal K e w) :
    mirror v * mirror w ∈ K := by
  have a := K.mul_mem h (K.inv_mem g)
  rwa [mul_inv_rev,mirror_inv,mirror_inv,←mul_assoc,mul_assoc (mirror v),
    mirror_twice,mul_one] at a

theorem normal.reflect (h : normal K e v) (g : normal K e w) : normal K e (mirror v w) := by
  rw [normal,conjugate,mirror_inv,mul_assoc (mirror v * mirror w)]
  exact K.mul_mem (h.two g) h

theorem normal.undo (h : normal K e v) (g : normal K e (mirror v w)) : normal K e w := by
  have a := h.reflect g
  rwa [←apply_mul,mirror_twice] at a

theorem normal.neg (h : normal K e (-v)) : normal K e v := by
  simpa only [neg_one_smul,neg_neg] using h.scale (by norm_num : (-1:ℝ) ≠ 0)

variable [FiniteDimensional ℝ E]

theorem orientation {v : E} (h : v ≠ 0) : orient (mirror v) = -1 := by
  change LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap = _
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton h, pow_one]

end Rotations

end CutOverlaps.History.Tail
end

/-! Two incommensurable angular increments suffice. A closed set of angles containing zero and closed under reflection in each of its elements contains the whole line once these two half-angles occur. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def periods (P : ℝ → Prop) : AddSubgroup ℝ where
  carrier := {t | ∀ x, P x ↔ P (x+t)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    exact (ha x).trans ((hb (x+a)).trans (by rw [add_assoc]))
  neg_mem' := by
    intro a ha x
    simpa only [add_assoc,neg_add_cancel,add_zero] using (ha (x + -a)).symm

theorem any_angle {P : ℝ → Prop} (closed : IsClosed {θ | P θ}) (z : P 0)
    (reflected : ∀ x y, P x → P y → P (2*x-y))
    (a : P (√2/2)) (b : P (1/2)) (θ : ℝ) : P θ := by
  have pair {u : ℝ} (h : P (u/2)) : u ∈ periods P := by
    intro x
    constructor
    · intro hx
      simpa only [show 2 * (u/2) - (2*0-x) = x+u by ring] using
        reflected _ _ h (reflected _ _ z hx)
    intro hx
    simpa only [show 2*0 - (2 * (u/2) - (x+u)) = x by ring] using
      reflected _ _ z (reflected _ _ h hx)
  have dense : Dense (AddSubgroup.closure ({√2,1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have sub : AddSubgroup.closure ({√2,1} : Set ℝ) ≤ periods P :=
    by
      rw [AddSubgroup.closure_le]
      exact Set.pair_subset_iff.mpr ⟨pair a,pair b⟩
  have included : (AddSubgroup.closure ({√2,1} : Set ℝ) : Set ℝ) ⊆ {x | P x} := by
    intro t ht
    have y := (sub ht 0).mp z
    simpa only [zero_add] using y
  exact closure_minimal included closed (dense θ)

end Rotations

end CutOverlaps.History.Tail
end

/-! Matching rectangles have p-mass π and q-mass π². Their restrictions are mutually absolutely continuous, unlike the global cut. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)
variable [MeasurableSingletonClass S]

theorem p_first (s : S) :
    m.p.fst.restrict (m.first s) = m.weight s • (m.tile s).joint.fst := by
  change (m.p.map Prod.fst).restrict _ = _
  rw [Measure.restrict_map measurable_fst (m.first_m s)]
  rw [m.restrict_single s (measurable_fst (m.first_m s)) (fun _ h => h.1)
    (fun _ _ hi hs => (Eq.symm hi.1).trans hs),Measure.map_smul]
  rfl

theorem p_second (s : S) :
    m.p.snd.restrict (m.second s) = m.weight s • (m.tile s).joint.snd := by
  change (m.p.map Prod.snd).restrict _ = _
  rw [Measure.restrict_map measurable_snd (m.second_m s)]
  rw [m.restrict_single s (measurable_snd (m.second_m s)) (fun _ h => h.2)
    (fun _ _ hi hs => (Eq.symm hi.2).trans hs),Measure.map_smul]
  rfl

theorem q_rect (s : S) :
    m.q.restrict (m.rect s) = (m.weight s)^2 •
      ((m.tile s).joint.fst.prod (m.tile s).joint.snd) := by
  rw [q,rect,←Measure.prod_restrict,m.p_first,m.p_second,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,sq]

theorem joint_mass (s : S) : m.p (m.rect s) = m.weight s := by
  rw [←Measure.restrict_apply_univ,m.p_rect,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]

theorem product_mass (s : S) : m.q (m.rect s) = (m.weight s)^2 := by
  rw [←Measure.restrict_apply_univ,m.q_rect,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]

theorem q_reference (s : S) : m.q.restrict (m.rect s) ≪ (m.tile s).base := by
  rw [m.q_rect,(m.tile s).product]
  exact (withDensity_absolutelyContinuous _ _).smul_left _

theorem reference_q (s : S) : (m.tile s).base ≪ m.q.restrict (m.rect s) := by
  rw [m.q_rect]
  exact (m.tile s).reference_product.smul_right (pow_ne_zero _ (m.live s))

theorem reverse (s : S) : m.q.restrict (m.rect s) ≪ m.p.restrict (m.rect s) := by
  rw [m.q_rect,m.p_rect]
  exact ((m.tile s).overlap.smul_right (m.live s)).smul_left _

variable [Countable S]

theorem ac : m.p ≪ m.q := by
  intro T h
  apply Measure.sum_apply_eq_zero.mpr
  intro s
  have sub : (m.tile s).joint ≪ m.q :=
    (withDensity_absolutelyContinuous _ _).trans
      ((m.reference_q s).trans Measure.absolutelyContinuous_restrict)
  exact (sub.smul_left _) h

omit [MeasurableSingletonClass S] in
theorem agree : ∀ᵐ z ∂m.p, m.L z.1 = m.R z.2 := by
  apply Measure.ae_sum_iff.mpr
  intro s
  rw [Measure.ae_ennreal_smul_measure_iff (m.live s)]
  exact (m.located s).mono (fun _ h => Eq.trans h.1 (Eq.symm h.2))

end Mixture

end CutOverlaps.History.Tail
end

/-! Normals in a coordinate two-plane. Reflection acts on their angle by the usual affine reflection modulo sign, and the operators vary continuously in norm. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def arc (e f : E) (x : ℝ) := Real.cos x • e + Real.sin x • f

structure Axes (e f : E) : Prop where
  first : ‖e‖ = 1
  last : ‖f‖ = 1
  orthogonal : ⟪e,f⟫ = 0

theorem arc_zero (e f : E) : arc e f 0 = e := by simp [arc]

theorem arc_continuous (e f : E) : Continuous (arc e f) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

namespace Axes
variable {e f : E} (a : Axes e f)
include a

theorem arc_inner (x y : ℝ) :
    ⟪arc e f x,arc e f y⟫ = Real.cos x * Real.cos y + Real.sin x * Real.sin y := by
  have h : ⟪f,e⟫ = 0 := (real_inner_comm e f).trans a.orthogonal
  simp only [arc,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    a.orthogonal,h,real_inner_self_eq_norm_sq,a.first,a.last]
  ring

theorem arc_unit (x : ℝ) : ‖arc e f x‖ = 1 := by
  have eq := a.arc_inner x x
  rw [real_inner_self_eq_norm_sq,←sq,←sq,Real.cos_sq_add_sin_sq] at eq
  nlinarith [norm_nonneg (arc e f x)]

theorem arc_ne (x : ℝ) : arc e f x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [a.arc_unit]; norm_num)

theorem arc_flip (x y : ℝ) :
    mirror (arc e f x) (arc e f y) = -arc e f (2*x-y) := by
  have C : Real.cos (2*x-y) =
      2 * (Real.cos x * Real.cos y + Real.sin x * Real.sin y) * Real.cos x - Real.cos y := by
    rw [Real.cos_sub,Real.cos_two_mul,Real.sin_two_mul]
    ring
  have S : Real.sin (2*x-y) =
      2 * (Real.cos x * Real.cos y + Real.sin x * Real.sin y) * Real.sin x - Real.sin y := by
    rw [Real.sin_sub,Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]
    ring
  rw [mirror_one (a.arc_unit _),a.arc_inner]
  simp only [arc,C,S,sub_smul,mul_smul,smul_add]
  abel

variable [FiniteDimensional ℝ E]

theorem continuous_mirror : Continuous (fun x => op (mirror (arc e f x))) := by
  apply continuous_clm_apply.mpr
  intro v
  simp only [act,mirror_one (a.arc_unit _)]
  exact continuous_const.sub
    ((continuous_const.mul ((arc_continuous e f).inner continuous_const)).smul
      (arc_continuous e f))

theorem closed_arc (H : Subgroup (O E)) : IsClosed {x | normal (limits H) e (arc e f x)} := by
  apply closed_limits H (fun x => mirror (arc e f x) * mirror e)
  · simp only [map_mul]
    exact a.continuous_mirror.mul continuous_const
  simp only [mul_inv_rev,mirror_inv,map_mul]
  exact continuous_const.mul a.continuous_mirror

end Axes

end Rotations

end CutOverlaps.History.Tail
end

/-! The exact product-cut density, including its zero value away from matching states. The formula refers to the native Radon–Nikodym derivative of the joint law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tile
variable (d : Tile X Y)

def k (z : X × Y) := (d.K z).toReal
def ab (z : X × Y) := (d.independent z).toReal

theorem k_m : Measurable d.k := d.known.ennreal_toReal
theorem ab_m : Measurable d.ab := d.independent_m.ennreal_toReal
theorem k_nonneg (z : X × Y) : 0 ≤ d.k z := ENNReal.toReal_nonneg
theorem ab_nonneg (z : X × Y) : 0 ≤ d.ab z := ENNReal.toReal_nonneg

theorem k_floor : ∀ᵐ z ∂d.base, 1 / 4 ≤ d.k z := by
  filter_upwards [d.finite,d.low] with z fin low
  have h := ENNReal.toReal_mono fin.ne low
  norm_num [ENNReal.toReal_div] at h
  exact h

theorem ab_floor : ∀ᵐ z ∂d.base, 1 / 16 ≤ d.ab z := by
  filter_upwards [d.independent_finite,d.independent_low] with z fin low
  have h := ENNReal.toReal_mono fin.ne low
  norm_num [ENNReal.toReal_div] at h
  exact h

end Tile

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)

def h (z : X × Y) := (m.p.rnDeriv m.q z).toReal

theorem h_m : Measurable m.h := (m.p.measurable_rnDeriv m.q).ennreal_toReal

theorem h_nonneg (z : X × Y) : 0 ≤ m.h z := ENNReal.toReal_nonneg

variable [MeasurableSingletonClass S]

theorem reference_joint (s : S) :
    m.p.restrict (m.rect s) = (m.tile s).base.withDensity (m.weight s • (m.tile s).K) := by
  rw [m.p_rect,withDensity_smul _ (m.tile s).known]
  rfl

theorem reference_product (s : S) :
    m.q.restrict (m.rect s) = (m.tile s).base.withDensity
      (m.weight s ^ 2 • (m.tile s).independent) := by
  rw [m.q_rect,(m.tile s).product,withDensity_smul _ (m.tile s).independent_m]

variable [Countable S]

theorem balance (s : S) : ∀ᵐ z ∂(m.tile s).base,
    m.weight s ^ 2 * (m.tile s).independent z * m.p.rnDeriv m.q z =
      m.weight s * (m.tile s).K z := by
  let a := m.weight s ^ 2 • (m.tile s).independent
  let b := m.weight s • (m.tile s).K
  have ma : Measurable a := (m.tile s).independent_m.const_smul _
  have mb : Measurable b := (m.tile s).known.const_smul _
  have mr := m.p.measurable_rnDeriv m.q
  have e := congrArg (fun μ : Measure (X × Y) => μ.restrict (m.rect s))
    (m.p.withDensity_rnDeriv_eq m.q m.ac)
  dsimp only at e
  rw [restrict_withDensity (m.rect_m s),m.reference_product,m.reference_joint,
    ←withDensity_mul _ ma mr] at e
  exact (withDensity_eq_iff_of_sigmaFinite (ma.mul mr).aemeasurable mb.aemeasurable).mp e

theorem density (s : S) : ∀ᵐ z ∂(m.tile s).base,
    m.h z = (m.tile s).k z / (m.π s * (m.tile s).ab z) := by
  filter_upwards [m.balance s,(m.tile s).ab_floor] with z eq pos
  have e := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,m.mass_eq] at e
  change m.π s ^ 2 * (m.tile s).ab z * m.h z = m.π s * (m.tile s).k z at e
  rw [eq_div_iff (mul_pos (m.positive s) (lt_of_lt_of_le (by norm_num) pos)).ne']
  apply mul_left_cancel₀ (m.positive s).ne'
  linear_combination e

theorem off : ∀ᵐ z ∂m.q, z ∈ m.mismatch → m.h z = 0 := by
  have null : m.p m.mismatch = 0 := ae_iff.mp m.agree
  have e := m.p.withDensity_rnDeriv_eq m.q m.ac
  rw [←e,withDensity_apply_eq_zero (m.p.measurable_rnDeriv m.q)] at null
  have v : ∀ᵐ z ∂m.q, z ∉ {z | m.p.rnDeriv m.q z ≠ 0} ∩ m.mismatch := by
    simpa [ae_iff] using null
  filter_upwards [v] with z hz he
  have zero : m.p.rnDeriv m.q z = 0 := by
    by_contra h
    exact hz ⟨h,he⟩
  rw [h,zero,ENNReal.toReal_zero]

end Mixture

end CutOverlaps.History.Tail
end

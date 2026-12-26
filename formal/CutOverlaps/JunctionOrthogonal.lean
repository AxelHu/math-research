import CommonStates.FixedState
import CutOverlaps.JunctionLocalization
import CutOverlaps.JunctionTileLaw

/-! Two specified plane rotations force every pair of reflections in the same plane into the operator-norm closure. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Axes
variable {e f : E} (a : Axes e f) {H : Subgroup (O E)}
variable (first : normal H e (arc e f (√2/2))) (second : normal H e (arc e f (1/2)))

include a first second

theorem every_angle (x : ℝ) : normal (limits H) e (arc e f x) := by
  refine any_angle (a.closed_arc H) ?_ ?_ (include_limits H first) (include_limits H second) x
  · rw [arc_zero]
    exact normal_base _ _
  intro u v hu hv
  have h := hu.reflect hv
  rw [a.arc_flip] at h
  exact h.neg

theorem plane (x y : ℝ) (h : x • e + y • f ≠ 0) :
    normal (limits H) e (x • e + y • f) := by
  let z : ℂ := ⟨x,y⟩
  have eq : ‖z‖ • arc e f z.arg = x • e + y • f := by
    rw [arc,smul_add,smul_smul,smul_smul,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have nz : ‖z‖ ≠ 0 := fun hz => h (eq.symm.trans (by rw [hz,zero_smul]))
  rw [←eq]
  exact (a.every_angle first second _).scale nz

end Axes

end Rotations

end CutOverlaps.History.Tail
end

/-! No extra common information survives in a matching rectangle. The state readers generate every common readout, including the canonical integer labels. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open CommonStates CommonStates.Readout

variable {T : Type*} [MeasurableSpace T]

namespace Tile
variable (d : Tile X Y)

omit [MeasurableSpace T] in
theorem constant {l : X → T} {r : Y → T} (h : ∀ᵐ z ∂d.joint, l z.1 = r z.2) :
    ∃ t, ∀ᵐ z ∂d.joint, l z.1 = t ∧ r z.2 = t := by
  have prod : ∀ᵐ z ∂d.joint.fst.prod d.joint.snd, l z.1 = r z.2 := d.overlap.ae_le h
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod prod).exists
  have col : ∀ᵐ z ∂d.joint, l x = r z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (show ∀ᵐ y ∂d.joint.snd, l x = r y from hx)
  refine ⟨l x,?_⟩
  filter_upwards [h,col] with z hz hcol
  exact ⟨hz.trans hcol.symm,hcol.symm⟩

theorem trivial : Trivial d.joint := by
  obtain ⟨n,eq⟩ := d.constant (greatest d.joint).agree
  exact trivial_of_constant d.ac ⟨n,eq.mono (fun _ h => h.1)⟩

end Tile

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)

variable [Countable S]

def readout : Readout m.p S := ⟨m.L,m.R,m.mL,m.mR,m.agree⟩

theorem ae_on (s : S) {P : X × Y → Prop} (h : ∀ᵐ z ∂m.p, P z) :
    ∀ᵐ z ∂(m.tile s).joint, P z :=
  (Measure.ae_ennreal_smul_measure_iff (m.live s)).mp (Measure.ae_sum_iff.mp h s)

variable [MeasurableSingletonClass S]

theorem factors (b : Readout m.p T) : m.readout.Factors b := by
  choose f hf using fun s => (m.tile s).constant (m.ae_on s b.agree)
  refine ⟨f,measurable_of_countable _,Measure.ae_sum_iff.mpr ?_⟩
  intro s
  rw [Measure.ae_ennreal_smul_measure_iff (m.live s)]
  filter_upwards [hf s,m.located s] with z hz inside
  change b.left z.1 = f (m.L z.1) ∧ b.right z.2 = f (m.R z.2)
  rw [show m.L z.1 = s from inside.1,show m.R z.2 = s from inside.2]
  exact hz

theorem canonical [MeasurableEq S] :
    ∃ f : S → ℕ, Function.Injective f ∧
      ∀ᵐ z ∂m.p, (greatest m.p).left z.1 = f (m.L z.1) ∧
        (greatest m.p).right z.2 = f (m.R z.2) := by
  obtain ⟨f,_,e⟩ := m.factors (greatest m.p)
  obtain ⟨g,_,h⟩ := greatest_factors m.ac m.readout
  refine ⟨f,Function.LeftInverse.injective (g := g) ?_,e⟩
  intro s
  obtain ⟨z,hz,hf,hg⟩ := ((m.located s).and ((m.ae_on s e).and (m.ae_on s h))).exists
  have x : m.readout.left z.1 = s := hz.1
  rw [←x,←hf.1,←hg.1]

end Mixture

end CutOverlaps.History.Tail
end

/-! A pointwise root estimate that is linear in the marginal variances. It avoids a product of two second moments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem four_costs (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg ((a+b)-(c+d))]

theorem root_point {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) (k p : ℝ) :
    (k - p * (x*y))^2 / (x*y) ≤ 64 * (k-1)^2 + 64 * (x-1)^2 +
      16 * x * (y-1)^2 + 4 * (1-p)^2 * (x*y) := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have q : 1 ≤ 16*(x*y) := by
    nlinarith only [mul_le_mul hx hy (by norm_num) px.le]
  have a := mul_le_mul_of_nonneg_left q (sq_nonneg (k-1))
  have b := mul_le_mul_of_nonneg_left q (sq_nonneg (x-1))
  have c := mul_le_mul_of_nonneg_left hy (show 0 ≤ x^2 * (y-1)^2 by positivity)
  rw [div_le_iff₀ (mul_pos px py)]
  have e : k - p * (x*y) = (k-1) + (1-x) + x*(1-y) + (1-p)*(x*y) := by ring
  rw [e]
  refine (four_costs _ _ _ _).trans ?_
  linear_combination 4*a + 4*b + 16*c

end CutOverlaps.History.Tail
end

/-! A single change of density gives the shifted second moment identity for arbitrary observable subsets. In particular the code-state weight cancels in the uncentred error. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def squareCost (a : ℝ) := ENNReal.ofReal (a^2)

theorem cost_m : Measurable squareCost := (measurable_id.pow_const 2).ennreal_ofReal

theorem cost_real (a : ℝ) : (squareCost a).toReal = a^2 := ENNReal.toReal_ofReal (sq_nonneg _)

theorem cost_zero : squareCost 0 = 0 := by simp [squareCost]

theorem cost_one : squareCost 1 = 1 := by simp [squareCost]

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)
variable [MeasurableSingletonClass S]
variable [Countable S]

theorem shifted (s : S) {D : Set (X × Y)} (known : MeasurableSet D) (a : ℝ) :
    ∫⁻ z in D ∩ m.rect s, squareCost (m.h z - a) ∂m.q =
      ∫⁻ z in D, ENNReal.ofReal (((m.tile s).k z - a * m.π s * (m.tile s).ab z)^2 /
        (m.tile s).ab z) ∂(m.tile s).base := by
  have mk : Measurable (fun z => squareCost (m.h z - a)) :=
    cost_m.comp (m.h_m.sub measurable_const)
  rw [←Measure.restrict_restrict known,m.reference_product,
    setLIntegral_withDensity_eq_setLIntegral_mul _ ((m.tile s).independent_m.const_smul _) mk known]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (m.density s),
    ae_restrict_of_ae (m.tile s).independent_finite,
    ae_restrict_of_ae (m.tile s).ab_floor] with z e fin lower
  have b : 0 < (m.tile s).ab z := lt_of_lt_of_le (by norm_num) lower
  have p := m.positive s
  change m.weight s ^ 2 * (m.tile s).independent z * ENNReal.ofReal ((m.h z - a)^2) = _
  rw [←ENNReal.ofReal_toReal fin.ne]
  change ENNReal.ofReal (m.π s) ^ 2 * ENNReal.ofReal ((m.tile s).ab z) * _ = _
  rw [←ENNReal.ofReal_pow p.le,←ENNReal.ofReal_mul (sq_nonneg _),
    ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) b.le),e]
  congr 1
  field_simp

theorem second_bound (s : S) {D : Set (X × Y)} (known : MeasurableSet D) :
    ∫⁻ z in D ∩ m.rect s, squareCost (m.h z) ∂m.q ≤
      16 * ∫⁻ z in D, squareCost ((m.tile s).k z) ∂(m.tile s).base := by
  have eq := m.shifted s known 0
  simp only [sub_zero,zero_mul] at eq
  have meas : Measurable (fun z => squareCost ((m.tile s).k z)) := cost_m.comp (m.tile s).k_m
  rw [eq,←lintegral_const_mul _ meas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (m.tile s).ab_floor] with z lower
  have b : 0 < (m.tile s).ab z := lt_of_lt_of_le (by norm_num) lower
  have h : ((m.tile s).k z)^2 / (m.tile s).ab z ≤ 16 * ((m.tile s).k z)^2 := by
    apply (div_le_iff₀ b).mpr
    nlinarith only [mul_le_mul_of_nonneg_left lower (sq_nonneg ((m.tile s).k z))]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),ENNReal.ofReal_ofNat,squareCost] using
    ENNReal.ofReal_le_ofReal h

end Mixture

end CutOverlaps.History.Tail
end

/-! Build every normal by adjoining one orthogonal coordinate to a smaller span. The reflection sending the first basis vector to a chosen direction in the span fixes the new coordinate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Subgroup (O E)} {e f : E}

theorem add_component (a : Axes e f)
    (plane : ∀ x y : ℝ, x • e + y • f ≠ 0 → normal K e (x • e + y • f))
    (v : E) (y : ℝ) (perp : ⟪v,f⟫ = 0) (h : v+y • f ≠ 0)
    (earlier : ‖v‖ • e - v ≠ 0 → normal K e (‖v‖ • e - v)) : normal K e (v+y • f) := by
  let w := ‖v‖ • e - v
  by_cases zero : w = 0
  · have eq := sub_eq_zero.mp zero
    rw [←eq] at h ⊢
    exact plane _ _ h
  have orth : ⟪w,f⟫ = 0 := by
    unfold w
    rw [inner_sub_left,real_inner_smul_left,a.orthogonal,perp,mul_zero,sub_zero]
  have fixed : mirror w f = f := by
    apply reflection_mem_subspace_eq_self
    exact mem_orthogonal_singleton_iff_inner_right.mpr orth
  have switched : mirror w (‖v‖ • e) = v :=
    reflection_sub (by rw [norm_smul,a.first,mul_one,Real.norm_of_nonneg (norm_nonneg _)])
  have eq : mirror w (‖v‖ • e + y • f) = v+y • f := by
    rw [map_add,switched,map_smul,fixed]
  rw [←eq]
  exact (earlier zero).reflect (plane _ _ (fun hz => h (eq.symm.trans (by rw [hz,map_zero]))))

variable {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E) (i : ι)

theorem axes {j : ι} (ne : i ≠ j) : Axes (B i) (B j) :=
  ⟨B.orthonormal.norm_eq_one _,B.orthonormal.norm_eq_one _,B.orthonormal.inner_eq_zero ne⟩

def ready (K : Subgroup (O E)) := ∀ j, i ≠ j → ∀ x y : ℝ,
  x • B i + y • B j ≠ 0 → normal K (B i) (x • B i + y • B j)

theorem by_sum (h : ready B i K) (D : Finset ι) (hi : i ∉ D) (x : ℝ) (u : ι → ℝ)
    (ne : x • B i + ∑ j ∈ D, u j • B j ≠ 0) :
    normal K (B i) (x • B i + ∑ j ∈ D, u j • B j) := by
  induction D using Finset.induction_on generalizing x u with
  | empty =>
    simp only [Finset.sum_empty,add_zero] at ne ⊢
    exact (normal_base K _).scale (fun hz => ne (by rw [hz,zero_smul]))
  | @insert j D hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    obtain ⟨ij,hi⟩ := hi
    rw [Finset.sum_insert hj,add_comm (u j • B j),←add_assoc] at ne ⊢
    refine add_component (axes B i ij) (h j ij) _ _ ?_ ne ?_
    · rw [inner_add_left,real_inner_smul_left,B.orthonormal.inner_eq_zero ij,mul_zero,
        zero_add,sum_inner]
      exact Finset.sum_eq_zero fun k hk => by
        rw [real_inner_smul_left,B.orthonormal.inner_eq_zero (show k ≠ j from
          fun e => hj (e ▸ hk)),mul_zero]
    intro nz
    let v := x • B i + ∑ k ∈ D, u k • B k
    have eq : ‖v‖ • B i - v = (‖v‖-x) • B i + ∑ k ∈ D, (-u k) • B k := by
      simp only [sub_smul,neg_smul,Finset.sum_neg_distrib]
      unfold v
      abel
    change ‖v‖ • B i - v ≠ 0 at nz
    change normal K (B i) (‖v‖ • B i - v)
    rw [eq] at nz ⊢
    exact ih hi _ (fun k => -u k) nz

theorem every_normal (h : ready B i K) (v : E) (hv : v ≠ 0) : normal K (B i) v := by
  have e := Finset.add_sum_erase Finset.univ (fun k => B.repr v k • B k) (Finset.mem_univ i)
  rw [B.sum_repr] at e
  rw [←e] at hv ⊢
  exact by_sum B i h _ (Finset.notMem_erase _ _) _ _ hv

end Rotations

end CutOverlaps.History.Tail
end

/-! Return the cut mixture to the two-sided process. The original density and the rectangular density have identical laws under their independent references. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts CommonStates.Process
variable {A : Type*} [MeasurableSpace A] [MeasurableSpace S]
namespace Mixture
variable (m : Mixture (Stream A) (Stream A) S)

def full : Measure (MobiusOverlaps.Cuts.Path A) := m.p.map sew

instance full_prob : IsProbabilityMeasure m.full :=
  Measure.isProbabilityMeasure_map sew_m.aemeasurable

theorem cut_full : m.full.map (cut 0) = m.p := by
  have eq : (cut 0 ∘ sew : Stream A × Stream A → _) = id := funext cut_sew
  rw [full,Measure.map_map (m_cut _) sew_m,eq,Measure.map_id]

theorem independent_full : (joint m.full 0).map (cut 0) = m.q := by
  have e : cut 0 ∘ splice 0 = (Prod.map past Junction.future :
      MobiusOverlaps.Cuts.Path A × MobiusOverlaps.Cuts.Path A → Stream A × Stream A) := by
    funext z
    change cut 0 (splice 0 (z.1,z.2)) = (past z.1,Junction.future z.2)
    rw [←sew_of,cut_sew]
  rw [joint,Measure.map_map (m_cut _) (measurable_splice _),e,
    ←Measure.map_prod_map _ _ past_m future_m,q,←m.cut_full,
    Measure.fst,Measure.snd,Measure.map_map measurable_fst (m_cut _),
    Measure.map_map measurable_snd (m_cut _)]
  rfl

def fullDensity (x : MobiusOverlaps.Cuts.Path A) :=
  (m.full.rnDeriv (joint m.full 0) x).toReal

theorem full_m : Measurable m.fullDensity :=
  (m.full.measurable_rnDeriv _).ennreal_toReal

theorem full_equiv : m.h ∘ cut 0 =ᵐ[joint m.full 0] m.fullDensity := by
  let e : MobiusOverlaps.Cuts.Path A ≃ᵐ Stream A × Stream A :=
    ⟨⟨cut 0,sew,sew_cut,cut_sew⟩,m_cut 0,sew_m⟩
  have emb : MeasurableEmbedding (cut (Λ := A) 0) := e.measurableEmbedding
  have h := emb.rnDeriv_map m.full (joint m.full 0)
  rw [m.cut_full,m.independent_full] at h
  exact h.mono fun _ hx => congrArg ENNReal.toReal hx

theorem density_law : (joint m.full 0).map m.fullDensity = m.q.map m.h := by
  rw [←m.independent_full,Measure.map_map m.h_m (m_cut _)]
  exact Measure.map_congr m.full_equiv.symm

variable [MeasurableSingletonClass S] [Countable S]

theorem domination : m.full ≪ joint m.full 0 := by
  apply ac_of_pair
  rw [m.cut_full]
  exact m.ac

def source (erg : Ergodic (MobiusOverlaps.Cuts.shift 1) m.full) : Junction.Law A :=
  ⟨m.full,erg,m.domination⟩

end Mixture

end CutOverlaps.History.Tail
end

/-! Transfer a genuine central event to the independent cut law. Its conditional input distribution is the reference distribution on that event, with the exact state-mass factor. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Center (d : Tile X Y) where
  event : Set (X × Y)
  known : MeasurableSet event
  unbiased : ∀ᵐ z ∂d.base.restrict event, d.independent z = 1

namespace Center
variable {d : Tile X Y}

def empty (d : Tile X Y) : Center d :=
  ⟨∅,MeasurableSet.empty,by simp⟩

theorem of_legs {U : Set (X × Y)}
    (l : ∀ᵐ z ∂d.base.restrict U, d.row z.1 = 1)
    (r : ∀ᵐ z ∂d.base.restrict U, d.col z.2 = 1) :
    ∀ᵐ z ∂d.base.restrict U, d.independent z = 1 := by
  filter_upwards [l,r] with z hl hr
  rw [Tile.independent,hl,hr,one_mul]

end Center

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)
variable [MeasurableSingletonClass S]

variable {s : S} (c : Center (m.tile s))

def peak := c.event ∩ m.rect s

theorem peak_m : MeasurableSet (m.peak c) := c.known.inter (m.rect_m s)

theorem q_peak :
    m.q.restrict (m.peak c) = m.weight s ^ 2 • (m.tile s).base.restrict c.event := by
  rw [peak,←Measure.restrict_restrict c.known,m.q_rect,Measure.restrict_smul,
    (m.tile s).product,restrict_withDensity c.known]
  have h : (m.tile s).independent =ᵐ[(m.tile s).base.restrict c.event] 1 := c.unbiased
  rw [withDensity_congr_ae h,withDensity_one]

theorem peak_mass : m.q.real (m.peak c) ≤ m.π s ^ 2 := by
  have h := measureReal_mono (μ := m.q) (show m.peak c ⊆ m.rect s from inter_subset_right)
  rw [measureReal_def,measureReal_def,m.product_mass,ENNReal.toReal_pow,m.mass_eq] at h
  exact h

variable [Countable S]

theorem central_formula : ∀ᵐ z ∂(m.tile s).base.restrict c.event,
    m.h z = (m.tile s).k z / m.π s := by
  filter_upwards [ae_restrict_of_ae (m.density s),c.unbiased] with z e eq
  rw [e,Tile.ab,eq,ENNReal.toReal_one,mul_one]

theorem central_on : ∀ᵐ z ∂m.q.restrict (m.peak c),
    m.h z = (m.tile s).k z / m.π s := by
  rw [m.q_peak,Measure.ae_ennreal_smul_measure_iff (pow_ne_zero _ (m.live s))]
  exact m.central_formula c

theorem central_tail (t : ℝ) :
    m.q.real ({z | t < m.h z} ∩ m.peak c) =
      m.π s ^ 2 * (m.tile s).base.real
        ({z | t * m.π s < (m.tile s).k z} ∩ c.event) := by
  have mt : MeasurableSet {z | t < m.h z} := measurableSet_lt measurable_const m.h_m
  have mk : MeasurableSet {z | t * m.π s < (m.tile s).k z} :=
    measurableSet_lt measurable_const (m.tile s).k_m
  rw [measureReal_def,←Measure.restrict_apply mt,m.q_peak,Measure.smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,m.mass_eq,
    measureReal_def,←Measure.restrict_apply mk]
  congr 2
  apply measure_congr
  filter_upwards [m.central_formula c] with z hz
  change (t < m.h z) = (t * m.π s < (m.tile s).k z)
  rw [hz,lt_div_iff₀ (m.positive s)]

end Mixture

end CutOverlaps.History.Tail
end

/-! The squared error of either conditional density cannot exceed the squared error of the joint kernel. No uniform integrability hypothesis is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem expectation_cost (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ≥0∞}
    (mf : Measurable f) (finite : ∫⁻ x, f x ∂ν ≠ ∞) :
    squareCost ((∫⁻ x, f x ∂ν).toReal - 1) ≤ ∫⁻ x, squareCost ((f x).toReal - 1) ∂ν := by
  let Z := fun x => (f x).toReal - 1
  let a := (∫⁻ x, f x ∂ν).toReal - 1
  have mc : Measurable (fun x => squareCost (Z x)) :=
    cost_m.comp (mf.ennreal_toReal.sub measurable_const)
  by_cases h : ∫⁻ x, squareCost (Z x) ∂ν = ∞
  · rw [show (∫⁻ x, squareCost ((f x).toReal - 1) ∂ν) = ∞ from h]
    exact le_top
  have it := integrable_toReal_of_lintegral_ne_top mf.aemeasurable finite
  have iz : Integrable Z ν := it.sub (integrable_const 1)
  have mean : ∫ x, Z x ∂ν = a := by
    rw [show Z = fun x => (f x).toReal - 1 from rfl,integral_sub it (integrable_const _),
      integral_toReal mf.aemeasurable (ae_lt_top mf finite),integral_const,probReal_univ,one_smul]
  have ic := integrable_toReal_of_lintegral_ne_top mc.aemeasurable h
  have cmp : ∀ x, 2*a * Z x - a^2 ≤ (squareCost (Z x)).toReal := by
    intro x
    rw [cost_real]
    nlinarith only [sq_nonneg (Z x - a)]
  have v := integral_mono ((iz.const_mul (2*a)).sub (integrable_const (a^2))) ic cmp
  simp only [Pi.sub_apply] at v
  rw [integral_sub (iz.const_mul _) (integrable_const _),integral_const_mul,mean,
    integral_const,probReal_univ,one_smul,integral_toReal mc.aemeasurable (ae_lt_top mc h)] at v
  exact (ENNReal.ofReal_le_iff_le_toReal h).mpr (show a^2 ≤ _ by linarith only [v])

namespace Tile
variable (d : Tile X Y)

def error := ∫⁻ z, squareCost (d.k z - 1) ∂d.base

theorem cost_mk : Measurable (fun z => squareCost (d.k z - 1)) :=
  cost_m.comp (d.k_m.sub measurable_const)

theorem row_error : ∫⁻ x, squareCost ((d.row x).toReal - 1) ∂d.left ≤ d.error := by
  rw [error,lintegral_prod _ d.cost_mk.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top d.row_m (by rw [d.row_total]; exact ENNReal.one_ne_top)] with x hx
  exact expectation_cost d.right (d.known.comp (measurable_const.prodMk measurable_id)) hx.ne

theorem col_error : ∫⁻ y, squareCost ((d.col y).toReal - 1) ∂d.right ≤ d.error := by
  rw [error,lintegral_prod_symm _ d.cost_mk.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top d.col_m (by rw [d.col_total]; exact ENNReal.one_ne_top)] with y hy
  exact expectation_cost d.left (d.known.comp (measurable_id.prodMk measurable_const)) hy.ne

end Tile

end CutOverlaps.History.Tail
end

/-! An operator-norm closure containing all pairs of reflections and only direct isometries is precisely the special orthogonal group. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {K : Subgroup (O E)} {e : E}

theorem parity (v : E) (h : ∀ x, x ≠ 0 → normal K v x) (l : List E) :
    (orient (l.map mirror).prod = 1 ∧ (l.map mirror).prod ∈ K) ∨
    (orient (l.map mirror).prod = -1 ∧ ∀ x : E, x ≠ 0 → mirror x * (l.map mirror).prod ∈ K) := by
  induction l with
  | nil => left; simp
  | cons x l ih =>
    simp only [List.map_cons,List.prod_cons]
    by_cases hz : x = 0
    · rw [hz,mirror_zero,one_mul]
      exact ih
    rw [map_mul,orientation hz]
    rcases ih with even | odd
    · refine Or.inr ⟨by rw [even.1,mul_one],fun y hy => ?_⟩
      rw [←mul_assoc]
      exact K.mul_mem ((h _ hy).two (h _ hz)) even.2
    exact Or.inl ⟨by rw [odd.1];norm_num,odd.2 x hz⟩

theorem rotations_in (h : ∀ v, v ≠ 0 → normal K e v) (g : O E) (det : orient g = 1) :
    g ∈ K := by
  obtain ⟨l,_,eq⟩ := LinearIsometryEquiv.reflections_generate_dim g
  change g = (l.map mirror).prod at eq
  subst g
  exact ((parity _ h l).resolve_right (fun x => by linarith only [x.1,det])).2

def special (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {L : E →L[ℝ] E | L.det = 1 ∧ ∀ x, ‖L x‖ = ‖x‖}

omit [FiniteDimensional ℝ E] in
theorem special_closed : IsClosed (special E) := by
  simp only [special,setOf_and,setOf_forall]
  exact (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter
    (isClosed_iInter fun x => isClosed_eq ((ContinuousLinearMap.apply ℝ E x).continuous.norm)
      continuous_const)

theorem special_image : special E = op '' {g : O E | orient g = 1} := by
  ext L
  constructor
  · intro h
    let i : E →ₗᵢ[ℝ] E := ⟨L.toLinearMap,h.2⟩
    let g := i.toLinearIsometryEquiv rfl
    have eq : op g = L := rfl
    refine ⟨g,?_,eq⟩
    change orient g = 1
    rw [orient_eq,eq]
    exact h.1
  rintro ⟨g,hg,rfl⟩
  exact ⟨(orient_eq _).symm.trans hg,fun x => g.norm_map x⟩

theorem closure_eq (hyp : ∀ g ∈ K, orient g = 1)
    (h : ∀ v, v ≠ 0 → normal (limits K) e v) :
    closure (op '' (K : Set (O E))) = special E := by
  have sub : op '' (K : Set (O E)) ⊆ special E := by
    rw [special_image]
    exact Set.image_mono (fun g hg => hyp g hg)
  refine Set.Subset.antisymm (closure_minimal sub special_closed) ?_
  rw [special_image]
  rintro _ ⟨g,hg,rfl⟩
  exact (approx_iff _ _).mp (rotations_in h g hg).1

end Rotations

end CutOverlaps.History.Tail
end

/-! Positive state masses force the sharp lower threshold, both at infinity and for the centred weak second moment. Boundedness is explicit since the displayed limits use real-valued suprema. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def profile (μ : Measure X) (f : X → ℝ) (t : ℝ) := t^2 * μ.real {x | t < f x}

def centered (f : X → ℝ) := fun x => |f x - 1|

def values (μ : Measure X) (f : X → ℝ) := profile μ f '' Ioi 0

def weak (μ : Measure X) (f : X → ℝ) := sSup (values μ f)

theorem profile_nn (μ : Measure X) (f : X → ℝ) (t : ℝ) : 0 ≤ profile μ f t :=
  mul_nonneg (sq_nonneg _) measureReal_nonneg

theorem values_nonempty (μ : Measure X) (f : X → ℝ) : (values μ f).Nonempty :=
  ⟨_,1,mem_Ioi.mpr zero_lt_one,rfl⟩

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)
variable [MeasurableSingletonClass S]

theorem all_atoms : CommonStates.Joint.atoms m.p m.L = univ := by
  apply Set.eq_univ_of_forall
  intro s
  have mass : m.p.real (m.rect s) = m.π s := by rw [measureReal_def,m.joint_mass,m.mass_eq]
  exact (m.positive s).trans_le (mass.symm.trans_le
    (measureReal_mono (μ := m.p) (fun _ hz => hz.1)))

variable [Countable S] [Infinite S]

theorem no_strict {C T : ℝ} (hc : C < 1/4) (ht : 0 < T) :
    ¬∀ t > T, profile m.q m.h t ≤ C := by
  intro h
  have f := (CommonStates.Joint.count_from_tail m.p m.mL m.mR m.agree m.ac hc ht h).1
  rw [m.all_atoms] at f
  exact infinite_univ f

theorem hot {C : ℝ} (hc : C < 1/4) : ∃ᶠ t in atTop, C < profile m.q m.h t := by
  apply frequently_atTop.mpr
  intro T
  by_contra! h
  have pos : 0 < max T 1 := one_pos.trans_le (le_max_right _ _)
  exact m.no_strict hc pos (fun t ht => h t ((le_max_left _ _).trans ht.le))

theorem quarter (bound : IsBoundedUnder (· ≤ ·) atTop (profile m.q m.h)) :
    1/4 ≤ limsup (profile m.q m.h) atTop := by
  exact (le_limsup_iff (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (profile_nn m.q m.h))) bound).mpr (fun _ => m.hot)

theorem quarter_centered (bound : BddAbove (values m.q (centered m.h))) :
    1/4 ≤ weak m.q (centered m.h) := by
  by_contra! h
  have unif : ∀ t > 0, profile m.q (centered m.h) t ≤ weak m.q (centered m.h) :=
    fun t ht => le_csSup bound ⟨t,ht,rfl⟩
  have f := (CommonStates.Joint.count_from_centered m.p m.mL m.mR m.agree m.ac h unif).1
  rw [m.all_atoms] at f
  exact infinite_univ f

end Mixture

end CutOverlaps.History.Tail
end

/-! Dominate the centred integrand using only two one-sided Jensen terms and a mass error. All terms are nonnegative quantities on the actual reference space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tile
variable (d : Tile X Y)

def vx (x : X) := squareCost ((d.row x).toReal - 1)
def vy (y : Y) := squareCost ((d.col y).toReal - 1)

theorem vx_m : Measurable d.vx := cost_m.comp (d.row_m.ennreal_toReal.sub measurable_const)
theorem vy_m : Measurable d.vy := cost_m.comp (d.col_m.ennreal_toReal.sub measurable_const)

def toll (p : ℝ) (z : X × Y) :=
  64 * squareCost (d.k z - 1) + 64 * d.vx z.1 + 16 * (d.row z.1 * d.vy z.2) +
    4 * squareCost (1-p) * d.independent z

theorem row_ok : ∀ᵐ z ∂d.base, 1/4 ≤ (d.row z.1).toReal ∧ d.row z.1 < ∞ := by
  have h : ∀ᵐ x ∂d.left, 1/4 ≤ (d.row x).toReal ∧ d.row x < ∞ := by
    filter_upwards [d.row_low,ae_lt_top d.row_m
      (by rw [d.row_total]; exact ENNReal.one_ne_top)] with x low fin
    exact ⟨by simpa [ENNReal.toReal_div] using ENNReal.toReal_mono fin.ne low,fin⟩
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem col_ok : ∀ᵐ z ∂d.base, 1/4 ≤ (d.col z.2).toReal := by
  have h : ∀ᵐ y ∂d.right, 1/4 ≤ (d.col y).toReal := by
    filter_upwards [d.col_low,ae_lt_top d.col_m
      (by rw [d.col_total]; exact ENNReal.one_ne_top)] with y low fin
    simpa [ENNReal.toReal_div] using ENNReal.toReal_mono fin.ne low
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem toll_point (p : ℝ) : ∀ᵐ z ∂d.base,
    ENNReal.ofReal ((d.k z - p*d.ab z)^2 / d.ab z) ≤ d.toll p z := by
  filter_upwards [d.row_ok,d.col_ok,d.independent_finite] with z left right fin
  have u : d.ab z = (d.row z.1).toReal * (d.col z.2).toReal := ENNReal.toReal_mul
  have h := ENNReal.ofReal_le_ofReal (root_point left.1 right (d.k z) p)
  rw [←u] at h
  have nn := d.ab_nonneg z
  have nonneg : 0 ≤ (d.row z.1).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)] at h
  have w : ENNReal.ofReal (d.ab z) = d.independent z := ENNReal.ofReal_toReal fin.ne
  simp only [ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal left.2.ne,w] at h
  simpa only [toll,vx,vy,squareCost,mul_assoc] using h

end Tile

end CutOverlaps.History.Tail
end

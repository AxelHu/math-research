import LatticeRead.Contraction
import LatticeRead.Profile

/-! # Weak convergence as finite measures -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section WeakBL

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : FiniteMeasure X} {M : ℤ → FiniteMeasure X}

omit [MetricSpace X] [BorelSpace X] [Nonempty X] in
lemma constant_mass (μ : FiniteMeasure X) :
    ∫ _ : X, (1:ℝ) ∂(μ : Measure X) = (μ.mass:ℝ) := by
  rw [integral_const,smul_eq_mul,mul_one,Measure.real_def,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal]

omit [MetricSpace X] [BorelSpace X] in
lemma quotient (μ : FiniteMeasure X) (hu : μ ≠ 0) (f : X → ℝ) :
    (∫ x, f x ∂(μ.normalize : Measure X)) =
      (∫ x, f x ∂(μ : Measure X)) / μ.mass := by
  rw [← μ.average_eq_integral_normalize hu,MeasureTheory.average,integral_smul_measure,
    smul_eq_mul,ENNReal.toReal_inv,div_eq_inv_mul,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

lemma scale_test {f : X → ℝ} {C : ℝ} (hc : ∀ x y, dist (f x) (f y) ≤ C)
    {K : ℝ≥0} (hk : LipschitzWith K f) :
    ∃ B : ℝ, 0 < B ∧ UnitTest (fun x ↦ f x / B) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let B := max (C+|f z|) ((K:ℝ)+1)
  have he : (K:ℝ)+1 ≤ B := le_max_right _ _
  have hb : 0 < B := lt_of_lt_of_le (by positivity) he
  have hv : ∀ x, |f x / B| ≤ 1 := by
    intro x
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    apply le_trans _ (le_max_left _ _)
    have hm := hc x z
    rw [Real.dist_eq] at hm
    have ht := abs_add_le (f x - f z) (f z)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add hm le_rfl)
  refine ⟨B,hb,⟨hk.continuous.measurable.div_const _,⟨1,hv⟩,?_⟩,hv⟩
  intro x y
  rw [← sub_div,abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm]
  have hd := hk.dist_le_mul x y
  rw [Real.dist_eq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) dist_nonneg)

end WeakBL

section Criterion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : FiniteMeasure X} {M : ℤ → FiniteMeasure X}

omit [MetricSpace X] [BorelSpace X] [Nonempty X] in
lemma mass_ne {μ : FiniteMeasure X} (hm : 0 < (μ.mass:ℝ)) : μ ≠ 0 := by
  apply μ.mass_nonzero_iff.mp
  intro hx
  rw [hx,NNReal.coe_zero] at hm
  exact lt_irrefl _ hm

theorem of_test (hm : 0 < (μ.mass:ℝ))
    (hu : ∀ f : X → ℝ, UnitTest f →
      Tendsto (fun n ↦ ∫ y, f y ∂(M n : Measure X)) atTop
        (𝓝 (∫ y, f y ∂(μ : Measure X)))) :
    Tendsto M atTop (𝓝 μ) := by
  have h₁ : UnitTest (fun _ : X ↦ (1:ℝ)) :=
    ⟨⟨measurable_const,⟨1,fun _ ↦ by simp⟩,fun _ _ ↦ by simp⟩, fun _ ↦ by simp⟩
  have ht := hu _ h₁
  simp_rw [constant_mass] at ht
  refine (FiniteMeasure.tendsto_normalize_iff_tendsto (mass_ne hm)).mp
    ⟨tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_,NNReal.tendsto_coe.mp ht⟩
  rintro f ⟨C,hC⟩ ⟨K,hK⟩
  obtain ⟨B,hB,hf⟩ := scale_test hC hK
  have hz := (hu _ hf).mul_const B
  simp only [integral_div,div_mul_cancel₀ _ hB.ne'] at hz
  rw [quotient μ (mass_ne hm)]
  apply (hz.div ht hm.ne').congr'
  filter_upwards [ht.eventually_const_lt hm] with n hn
  exact (quotient _ (mass_ne hn) f).symm

end Criterion

section LevelMeasure

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}

def scale (ν : Measure X) [IsFiniteMeasure ν] (v : ℝ) : FiniteMeasure X :=
  ⟨ENNReal.ofReal v • ν,⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

lemma scale_integral (ν : Measure X) [IsFiniteMeasure ν] {v : ℝ} (hv : 0 ≤ v) (f : X → ℝ) :
    (∫ x, f x ∂(scale ν v : Measure X)) = v * ∫ x, f x ∂ν := by
  change (∫ x, f x ∂(ENNReal.ofReal v • ν)) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hv]

namespace Profile
variable (P : Profile ν G)
include P

lemma limited (t : ℝ) : IsFiniteMeasure (ν.restrict {y | exp t < G y}) := by
  have he : MeasurableSet {y | exp t < G y} := measurableSet_lt measurable_const P.meas
  have ht : Integrable ({y | exp t < G y}.indicator (fun _ ↦ exp t)) ν := by
    simpa only [Set.indicator,Set.mem_setOf_eq,high] using P.upper t
  have hd := (integrable_indicator_iff he).mp ht
  exact (integrable_const_iff.mp hd).resolve_left (exp_pos t).ne'

def levels (P : Profile ν G) (t : ℝ) : FiniteMeasure X :=
  letI := P.limited t
  scale (ν.restrict {y | exp t < G y}) (exp t)

lemma integrate (t : ℝ) (f : X → ℝ) :
    (∫ x, f x ∂(P.levels t : Measure X)) = reading ν G high t f := by
  haveI := P.limited t
  have he : MeasurableSet {y | exp t < G y} := measurableSet_lt measurable_const P.meas
  rw [levels,scale_integral _ (exp_pos _).le,← integral_indicator he,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [Set.indicator,Set.mem_setOf_eq,high,mul_ite,mul_zero]
  rw [mul_comm]

end Profile

end LevelMeasure

section WeakLevel

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] [BorelSpace X] [Nonempty X]
    {k : ℝ → ℝ} {C c : ℝ → ℝ}

theorem TailLaw.weak (U : TailLaw ν η G h k) (P : Profile ν G)
    (s : Strict h C (superlevel ν G) c k) (hh : 0 < h) (x : ℝ) :
    Tendsto (fun n : ℤ ↦ P.levels (x+n*h)) atTop (𝓝 (scale η (k x))) := by
  have hk : 0 < k x := (div_pos hh (sub_pos.mpr (one_lt_exp_iff.mpr hh))).trans_le
    (s.size x).1
  have hm : 0 < ((scale η (k x)).mass : ℝ) := by
    rw [← constant_mass,scale_integral _ hk.le]
    simpa using hk
  apply of_test hm
  intro f hf
  rw [scale_integral _ hk.le]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [U x (ε/2) (half_pos hε)] with n hn
  rw [P.integrate,Real.dist_eq]
  exact (hn f hf).trans_lt (half_lt_self hε)

end WeakLevel

end LatticeRead
end

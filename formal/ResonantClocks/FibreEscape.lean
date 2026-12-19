import ResonantClocks.CylinderScale
import Mathlib.MeasureTheory.Integral.Marginal

/-! Disintegrate at just the coordinate detected by a first derivative.
All other coordinates stay fixed. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

section
variable {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*}
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem fibre_bound {S : Set (∀ i, Y i)} (hs : MeasurableSet S) (i : J)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z, (μ i).real (Function.update z i ⁻¹' S) ≤ b) :
    (Measure.pi μ).real S ≤ b := by
  let f : (∀ i, Y i) → ℝ≥0∞ := S.indicator 1
  let g : (∀ i, Y i) → ℝ≥0∞ := fun _ => ENNReal.ofReal b
  have he : lmarginal μ {i} f ≤ lmarginal μ {i} g := by
    rw [lmarginal_singleton,lmarginal_singleton]
    intro z
    change (∫⁻ y, f (Function.update z i y) ∂μ i) ≤ ∫⁻ _ : Y i, ENNReal.ofReal b ∂μ i
    have eq : (fun y => f (Function.update z i y)) = (Function.update z i ⁻¹' S).indicator 1 := by
      funext y
      exact (Set.indicator_comp_right (s := S) (g := 1) (Function.update z i)).symm
    rw [eq,lintegral_indicator_one ((measurable_update z) hs),lintegral_const,
      measure_univ,mul_one]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr (h z)
  have hm := lintegral_le_of_lmarginal_le (μ := μ) {i} (f := f) (g := g)
    (measurable_const.indicator hs) measurable_const he
  unfold f g at hm
  rw [lintegral_indicator_one hs,lintegral_const,measure_univ,mul_one] at hm
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mp hm

end

omit [Fintype I] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] in
theorem diff_update (z : (∀ i, E i)) (i : I) (x y : E i) :
    Function.update z i y - Function.update z i x = Pi.single i (y-x) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj,Pi.single_eq_of_ne hj]

abbrev law := Measure.pi (fun i => (D i).measure)

theorem large_slope (hf : ∀ i, (D i).Full) (i : I) (v : E i) {C : ℝ} (hC : 0 ≤ C) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (S : Set (∀ i, E i)), MeasurableSet S →
        (∀ x ∈ S, ∃ l : (∀ i, E i) →L[ℝ] ℝ, exp (-(a*t)) ≤ ‖l (Pi.single i v)‖ ∧
          ∀ y ∈ S, ‖l (y-x)‖ ≤ 2 * exp (-t) + C * ‖y-x‖^2) →
        (law D).real S ≤ exp (-(c*t)) := by
  obtain ⟨c,hc,h⟩ := escape (D i) (hf i) hC
  let a := rate (D i) / 2
  have ha : 0 < a := half_pos (rate_pos (D i))
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [h, price_of_constant ‖v‖ ha] with t ht hprice
  intro S hs hh
  apply fibre_bound _ hs i (exp_pos _).le
  intro z
  apply ht _ ((measurable_update z) hs)
  intro x hx
  obtain ⟨l,hl,hp⟩ := hh _ hx
  let l' := l.comp (ContinuousLinearMap.single ℝ E i)
  refine ⟨l',?_,?_⟩
  · have hv : exp (-(rate (D i)*t)) * ‖v‖ < exp (-(a*t)) := by
      rw [show -(rate (D i)*t) = -(a*t) + -(a*t) by unfold a; ring,exp_add,
        mul_assoc,mul_comm (exp _) ‖v‖]
      exact mul_lt_of_lt_one_right (exp_pos _) (by linarith)
    by_contra! hlt
    have hu : exp (-(a*t)) ≤ ‖l'‖ * ‖v‖ := hl.trans (l'.le_opNorm v)
    exact (hu.trans_lt ((mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)).trans_lt hv)).false
  · intro y hy
    have hu := hp _ hy
    rw [diff_update,Pi.norm_single] at hu
    exact hu

end ResonantClocks.Sublevel

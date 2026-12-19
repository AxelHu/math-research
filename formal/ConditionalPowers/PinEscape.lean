import ConditionalPowers.PinSlabRecurrence
import Mathlib.MeasureTheory.Measure.Support

/-! Turning a point of the support into one missed component of an
arbitrarily overlapping finite affine mixture. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Metric Filter Topology Set StoppedDoubleDeletion

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

theorem support_escape (μ : Measure X) [IsProbabilityMeasure μ]
    {δ R a : ℝ} (ha : 0 ≤ a) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hsmall : a*R ≤ δ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (b : I → X) (A : I → X →L[ℝ] X)
    (hA : ∀ i, ‖A i‖ ≤ a)
    (hm : μ = mixture p μ (fun i x => b i + A i x))
    (L : X →L[ℝ] ℝ) (hL : ‖L‖ = 1) (c : ℝ)
    (z : X) (hz : z ∈ μ.support) (hfar : 3*δ < |L z - c|) :
    ∃ i, 0 < p i ∧ ∀ᵐ x ∂μ, δ < |L (b i + A i x) - c| := by
  let S := {x | 3*δ < |L x - c|}
  have ho : IsOpen S := isOpen_lt continuous_const (L.continuous.sub continuous_const).abs
  have hμ : 0 < μ S := (Measure.mem_support_iff_forall z).mp hz S (ho.mem_nhds hfar)
  have h : 0 < μ.real S := ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)
  let F := fun i x => b i + A i x
  have hf : ∀ i, Measurable (F i) := fun i => (continuous_const.add (A i).continuous).measurable
  rw [mixture_real μ p hp F hf hm ho.measurableSet] at h
  obtain ⟨i,hi⟩ : ∃ i, 0 < p i * μ.real (F i ⁻¹' S) := by
    by_contra! hn
    exact not_le.mpr h (Finset.sum_nonpos (fun i _ => hn i))
  have hp' : 0 < p i := pos_of_mul_pos_left hi measureReal_nonneg
  have hpre : μ (F i ⁻¹' S) ≠ 0 := by
    intro he
    simp [Measure.real,he] at hi
  have witness : ∃ x, x ∈ F i ⁻¹' S ∧ ‖x‖ ≤ R := by
    by_contra! hn
    apply hpre
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hR] with x hx
    exact fun h => not_lt.mpr hx (hn x h)
  obtain ⟨x,hx,hx'⟩ := witness
  have small (w : X) (hw : ‖w‖ ≤ R) : ‖A i w‖ ≤ δ :=
    (A i).le_opNorm w |>.trans ((mul_le_mul (hA i) hw (norm_nonneg _) ha).trans hsmall)
  refine ⟨i,hp',?_⟩
  filter_upwards [hR] with y hy
  have hb : ‖F i x - b i‖ ≤ δ := by simpa [F] using small x hx'
  exact leaves hL (show 3*δ < |L (F i x) - c| from hx) hb (small y hy)

end ConditionalPowers.PinSlab

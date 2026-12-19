import ResonantClocks.CodedEscape
import SimilarityDimension.Speed

/-! Linear tests on a rescaled copy. No normalization by the distance
from the hyperplane to the origin is needed. -/
noncomputable section
namespace ResonantClocks.CodedEscape
open MeasureTheory Filter Topology Real
open SimilarityDimension SimilarityDimension.SIFS PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension
open scoped ENNReal

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : SIFS A E)

theorem linear_avoidance (hf : D.Full) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (S : Set E), MeasurableSet S → ∀ (x : E) (l : E →L[ℝ] ℝ), 0 < ‖l‖ →
      (∀ ω, D.code ω ∈ S → ‖l (D.code ω - x)‖ ≤ exp (-(τ*t)) / 2 * ‖l‖) →
      D.measure.real S ≤ exp (-(c*t)) := by
  obtain ⟨c,hc,h⟩ := infinite_avoidance D hf hτ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with t ht
  intro S hs x l hl hh
  obtain ⟨v,hv⟩ := ContinuousLinearMap.exists_ne_zero (norm_pos_iff.mp hl)
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => hv (by rw [he,map_zero]))
  let p : Param E := (- (l x • v), l.smulRight v)
  have hp : ‖l‖ * ‖v‖ ≤ ‖p‖ := by
    rw [← ContinuousLinearMap.norm_smulRight_apply]
    exact norm_snd_le p
  apply ht S hs p ((mul_pos hl hv').trans_le hp)
  intro ω hω
  have he : evalAt (D.code ω) p = l (D.code ω - x) • v := by
    rw [map_sub,sub_smul,sub_eq_add_neg,add_comm]
    rfl
  rw [he,norm_smul]
  refine (mul_le_mul_of_nonneg_right (hh ω hω) hv'.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

omit [Fintype A] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rotated_norm (l : E →L[ℝ] ℝ) (O : E ≃ₗᵢ[ℝ] E) :
    ‖l‖ ≤ ‖l.comp O.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  apply l.opNorm_le_bound (norm_nonneg _)
  intro x
  have h := (l.comp O.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (O.symm x)
  simpa using h

theorem on_preimage {τ c t : ℝ}
    (ht : ∀ (S : Set E), MeasurableSet S → ∀ (x : E) (l : E →L[ℝ] ℝ), 0 < ‖l‖ →
      (∀ ω, D.code ω ∈ S → ‖l (D.code ω - x)‖ ≤ exp (-(τ*t)) / 2 * ‖l‖) →
      D.measure.real S ≤ exp (-(c*t)))
    {S : Set E} (hs : MeasurableSet S) {n : ℕ} (w : W A n)
    (h : ∀ x ∈ S, ∃ l : E →L[ℝ] ℝ, 0 < ‖l‖ ∧
      ∀ y ∈ S, ‖y-x‖ ≤ D.L w * (2 * D.radius) →
        ‖l (y-x)‖ ≤ D.L w * (exp (-(τ*t)) / 2 * ‖l‖)) :
    D.measure.real (D.F w ⁻¹' S) ≤ exp (-(c*t)) := by
  have hm : MeasurableSet (D.F w ⁻¹' S) := by
    have hc : Continuous (D.F w) := by unfold F; fun_prop
    exact hc.measurable hs
  by_cases hw : ∃ ω, D.F w (D.code ω) ∈ S
  · obtain ⟨ω,hω⟩ := hw
    obtain ⟨l,hl,hh⟩ := h _ hω
    let l' := l.comp (D.O w).toContinuousLinearEquiv.toContinuousLinearMap
    have hle : ‖l‖ ≤ ‖l'‖ := rotated_norm l (D.O w)
    apply ht _ hm (D.code ω) l' (hl.trans_le hle)
    intro u hu
    have hd : ‖D.F w (D.code u) - D.F w (D.code ω)‖ ≤ D.L w * (2 * D.radius) := by
      rw [D.F_dist]
      apply mul_le_mul_of_nonneg_left _ (D.Lpos w).le
      exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (norm_code D u) (norm_code D ω))
    have hv := hh _ hu hd
    rw [F,F,add_sub_add_left_eq_sub,←smul_sub,←map_sub,map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (D.Lpos _)] at hv
    exact ((le_of_mul_le_mul_left hv (D.Lpos w))).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
  · have he := code_cap D hm (n := 0) (fun _ => 0) (fun _ => le_rfl)
      (fun _ => zero_le_one) (fun ω hω => (hw ⟨ω,hω⟩).elim)
    rw [mean_const] at he
    exact he.trans (exp_pos _).le

end ResonantClocks.CodedEscape

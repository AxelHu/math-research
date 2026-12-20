import SpectralThresholds.Systems

/-! Orthogonality on the invariant sigma field. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma conditional_square {f : α → ℂ} (hf : MemLp f 2 μ) (T : α → α) :
    (fun x => (energy μ T f x : ℂ)) =ᵐ[μ] μ[f * star f | invariants T] := by
  have he : Complex.ofRealCLM ∘ (fun x => ‖f x‖^2) = f * star f := by
    funext x
    change (↑(‖f x‖^2) : ℂ) = f x * conj (f x)
    rw [Complex.sq_norm, Complex.mul_conj]
  rw [← he]
  exact Complex.ofRealCLM.comp_condExp_comm (sq_integrable hf)

namespace Packet

variable (F : Packet μ T)

lemma off_diagonal (hT : MeasurePreserving T μ μ) {c d : ℂ}
    (hc : c ∈ F.freq) (hd : d ∈ F.freq) (hne : c ≠ d) :
    μ[F.part c * star (F.part d) | invariants T] =ᵐ[μ] 0 := by
  have hu : c * conj d ≠ 1 := by
    intro he
    have hw : conj d * d = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, F.unit d hd]
      norm_num
    apply hne
    calc
      c = c * (conj d * d) := by rw [hw, mul_one]
      _ = d := by rw [← mul_assoc, he, one_mul]
  apply mean_eigen_zero hT ((F.square c hc).integrable_mul (F.square d hd).star) hu
  filter_upwards [F.eigen c hc, F.eigen d hd] with x hx hy
  change F.part c (T x) = c * F.part c x at hx
  change F.part d (T x) = d * F.part d x at hy
  change F.part c (T x) * conj (F.part d (T x)) =
    (c * conj d) * (F.part c x * conj (F.part d x))
  rw [hx, hy, map_mul]
  ring

lemma diagonal (hT : MeasurePreserving T μ μ) {c : ℂ} (hc : c ∈ F.freq) :
    μ[F.part c * star (F.part c) | invariants T] =ᵐ[μ]
      (fun x => (↑(‖F.part c x‖^2) : ℂ)) := by
  have hm := F.norm_measurable hT hc
  have hs : AEStronglyMeasurable[invariants T] (fun x => ‖F.part c x‖^2) μ := by
    simpa only [pow_two] using hm.mul hm
  have he := condExp_of_aestronglyMeasurable' (invariants_le T)
    hs (sq_integrable (F.square c hc))
  exact (conditional_square (F.square c hc) T).symm.trans
    (he.fun_comp Complex.ofReal)

lemma row (hT : MeasurePreserving T μ μ) {c : ℂ} (hc : c ∈ F.freq) :
    μ[∑ d ∈ F.freq, F.part c * star (F.part d) | invariants T] =ᵐ[μ]
      (fun x => (↑(‖F.part c x‖^2) : ℂ)) := by
  have hint (d) (hd : d ∈ F.freq) :=
    (F.square c hc).integrable_mul (F.square d hd).star
  apply (condExp_finset_sum hint (invariants T)).trans
  have h : ∀ᵐ x ∂μ, ∀ d ∈ F.freq, d ≠ c →
      μ[F.part c * star (F.part d) | invariants T] x = 0 := by
    apply (ae_ball_iff F.freq.countable_toSet).mpr
    intro d hd
    by_cases e : d = c
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    · exact (F.off_diagonal hT hc hd (Ne.symm e)).mono fun _ hx _ => hx
  filter_upwards [h, F.diagonal hT hc] with x hx e
  rw [sum_apply, sum_eq_single_of_mem c hc hx]
  exact e

theorem orthogonal (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, energy μ T F.value x = ∑ c ∈ F.freq, ‖F.part c x‖^2 := by
  have hrow : ∀ᵐ x ∂μ, ∀ c ∈ F.freq,
      μ[∑ d ∈ F.freq, F.part c * star (F.part d) | invariants T] x =
      (↑(‖F.part c x‖^2) : ℂ) :=
    (ae_ball_iff F.freq.countable_toSet).mpr fun _ hc => F.row hT hc
  have hint (c) (hc : c ∈ F.freq) :
      Integrable (∑ d ∈ F.freq, F.part c * star (F.part d)) μ :=
    integrable_finset_sum' _ fun d hd =>
      (F.square c hc).integrable_mul (F.square d hd).star
  have he : F.value * star F.value =
      ∑ c ∈ F.freq, ∑ d ∈ F.freq, F.part c * star (F.part d) := by
    rw [value, star_sum, sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  have hc := conditional_square F.mem T
  rw [he] at hc
  filter_upwards [hc, hrow, condExp_finset_sum hint (invariants T)] with x hx hy hz
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  refine hx.trans (hz.trans ?_)
  rw [sum_apply]
  exact sum_congr rfl hy

end Packet
end SpectralThresholds

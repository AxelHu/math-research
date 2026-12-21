import CutOverlaps.QuoteRow
import CutOverlaps.QuoteRecovery

/-! Smoothing a conditional information value from below.
The mean smoothing cost depends only on the target alphabet,
uniformly in the size and probabilities of the history. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Cells Ω} {δ : ℝ}

theorem inverse_chance (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Cells Ω) :
    (∫ x, Real.exp (score μ univ X Y x * Real.log 2) ∂μ) ≤ X.parts.card := by
  have q : Quote μ X Y X.parts.card (fun _ => 0) := by
    refine ⟨Known.const _ _,fun _ => ⟨fun _ => 1,fun _ => zero_le_one,by simp,?_⟩⟩
    intro y _ _
    simp [codeWeight]
  simpa only [payoff,sub_zero,one_mul,integral_const,probReal_univ,one_smul] using
    q.weighted (Known.const Y 1) (fun _ => zero_le_one)

theorem smooth_price {z : ℝ} (p : 0 < z) (hd : 0 < δ) :
    bits z ≤ max 0 (bits (z+δ)) + (δ / Real.log 2)*Real.exp (bits z * Real.log 2) := by
  have log := Real.log_le_sub_one_of_pos (div_pos (add_pos p hd) p)
  rw [Real.log_div (add_pos p hd).ne' p.ne',add_div,div_self p.ne'] at log
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  unfold bits
  rw [div_mul_cancel₀ _ log_two_pos.ne',Real.exp_neg,Real.exp_log p]
  rw [div_mul_eq_mul_div,←add_div,div_le_div_iff_of_pos_right log_two_pos,←div_eq_mul_inv]
  linarith only [log]

def soft (μ : Measure Ω) (X Y : Cells Ω) (δ : ℝ) (x : Ω) :=
  max 0 (bits (chance μ X Y x + δ))

omit [IsProbabilityMeasure μ] in
theorem soft_known : (Y.pair X).Known (soft μ X Y δ) :=
  (chance_known μ X Y).comp (fun t => max 0 (bits (t+δ)))

theorem soft_mean (hd : 0 < δ) :
    entropy μ univ X Y ≤ (∫ x, soft μ X Y δ x ∂μ) + (δ/Real.log 2)*X.parts.card := by
  have it := ((Known.score μ X Y).comp (fun t => Real.exp (t*Real.log 2))).integrable μ
  rw [entropy,setIntegral_univ]
  refine le_trans ?_ (add_le_add (le_refl (∫ x, soft μ X Y δ x ∂μ))
    (mul_le_mul_of_nonneg_left (inverse_chance μ X Y) (div_nonneg hd.le log_two_pos.le)))
  rw [←integral_const_mul,←integral_add (soft_known.integrable μ) (it.const_mul _)]
  refine integral_mono_ae (score_integrable _ _ _ _) ((soft_known.integrable μ).add
    (it.const_mul _)) ?_
  filter_upwards [live_chance μ X Y,Angles.live_ae μ (Y.pair X)] with x pos live
  simp only [score_chance μ X Y live,soft]
  exact smooth_price pos hd

end CutOverlaps.Cells

import PairedEntropy.Information

/-! Linear KL charge for a rare event, including null atoms. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] (ν μ : Law Ω)

theorem exp_event (hac : ν.Dominated μ) (E : Ω → Prop) (b : ℝ) :
    b * ν.mass E ≤ ν.kl μ + (exp b - 1)*μ.mass E := by
  have h (x) (_ : x ∈ (univ : Finset Ω)) :
      b * (if E x then ν.w x else 0) ≤ ν.w x * log (ν.w x / μ.w x) +
        (exp b - 1)*(if E x then μ.w x else 0) + μ.w x - ν.w x := by
    by_cases he : E x
    · rw [if_pos he,if_pos he]
      rcases (ν.nonneg x).eq_or_lt with h|h
      · rw [← h]
        linarith only [mul_nonneg (exp_pos b).le (μ.nonneg x)]
      have hp := hac x h
      have hq := mul_pos (exp_pos b) hp
      have ht := Law.entropy_tangent h.le hq.le (fun _ => hq)
      rw [log_div h.ne' hq.ne',log_mul (exp_pos b).ne' hp.ne',log_exp] at ht
      rw [log_div h.ne' hp.ne']
      linarith only [ht]
    · rw [if_neg he,if_neg he]
      linarith only [Law.entropy_tangent (ν.nonneg x) (μ.nonneg x) (hac x)]
  have ht := sum_le_sum h
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,ν.total,μ.total,← mul_sum] at ht
  exact ht.trans_eq (add_sub_cancel_right _ _)

theorem exp_symbol [Fintype K] (hac : ν.Dominated μ) (g : Ω → K) (E : Ω → Prop)
    (hE : Known g E) (b : ℝ) :
    b * ν.mass E ≤ ν.cost μ g + (exp b - 1)*μ.mass E := by
  let A k := ∃ y, g y = k ∧ E y
  have he : (fun x => A (g x)) = E := by
    funext x
    apply propext
    exact ⟨fun ⟨y,h,h'⟩ => (hE y x h).mp h',fun hx => ⟨x,rfl,hx⟩⟩
  have ht := exp_event (ν.read g) (μ.read g) (ν.read_dom μ hac g) A b
  rwa [Law.read_mass,Law.read_mass,he] at ht

theorem exp_child [Fintype I] [Fintype K] (hac : ν.Dominated μ) (f : Ω → I)
    (g : Ω → K) (E : Ω → Prop) (hE : Known g E) {b p : ℝ} (hb : 0 ≤ b)
    (hp : ∀ x, 0 < μ.w x → (μ.fibre f (f x)).mass E ≤ p) :
    b * ν.mass E ≤ ν.ev (ν.localCost μ f g) + (exp b - 1)*p := by
  rw [← Law.ev_indicator,← ν.ev_conditional f, ← Law.ev_scale,
    ← ν.ev_const ((exp b - 1)*p), ← Law.ev_add]
  apply ν.ev_mono
  intro x hx
  rw [Law.conditional,Law.ev_indicator]
  exact (exp_symbol _ _ (ν.fibre_dom μ hac f hx) g E hE b).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp x (hac x hx))
      (sub_nonneg.mpr (one_le_exp_iff.mpr hb))))

end PairedEntropy

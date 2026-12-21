import PairedEntropy.Information

/-! A single likelihood comparison at each terminal depth, with exceptions under the original law. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] (ν μ : Law Ω)

def over (E : Ω → Prop) (f : Ω → I) (g : Ω → K) (A : ℝ) (x : Ω) : Prop :=
  E x ∧ exp (-A) < (μ.fibre f (f x)).massAt g x

theorem likelihood (hac : ν.Dominated μ) {E : Ω → Prop} {A : ℝ}
    (hf : ∀ x, 0 < ν.w x → E x) (f : Ω → I) (g : Ω → K) :
    A - A * ν.mass (over μ E f g A) ≤ ν.ev (info μ f g) := by
  rw [← Law.ev_indicator,← Law.ev_scale]
  rw [show A - ν.ev (fun x => A * mark (over μ E f g A x)) =
      ν.ev (fun x => A - A * mark (over μ E f g A x)) by rw [Law.ev_sub,Law.ev_const]]
  apply ν.ev_mono
  intro x hx
  have hp := hac x hx
  by_cases hb : over μ E f g A x
  · simpa [mark,hb] using info_nonneg μ f g hp
  have hl : (μ.fibre f (f x)).massAt g x ≤ exp (-A) :=
    le_of_not_gt fun h => hb ⟨hf x hx,h⟩
  have h₀ : 0 < (μ.fibre f (f x)).w x := by
    rw [μ.fibre_eq f hp rfl]
    exact div_pos hp (μ.massAt_pos f hp)
  have ht := log_le_log ((μ.fibre f _).massAt_pos g h₀) hl
  rw [log_exp] at ht
  simpa [mark,hb,info] using neg_le_neg ht

theorem endpoint [Fintype I] [Fintype K] (hac : ν.Dominated μ)
    {E : Ω → Prop} {A D e : ℝ} (hf : ∀ x, 0 < ν.w x → E x)
    {f : Ω → I} {g : Ω → K} (hr : Refines f g)
    (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hb : ∀ S, ν.mass S ≤ D * μ.mass S)
    (he : μ.mass (over μ E f g A) ≤ e) :
    A - ν.kl μ - D * (A * e) ≤ increase ν f g := by
  have ht := (hb _).trans (mul_le_mul_of_nonneg_left he hd)
  linarith only [likelihood ν μ hac (A:=A) hf f g, mul_le_mul_of_nonneg_left ht ha,
    cross_lower ν μ hac hr]

end PairedEntropy

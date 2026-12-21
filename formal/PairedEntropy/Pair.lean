import PairedEntropy.Selected

/-! The two conditional entropies have different conditioning variables. Pair only their numerical values. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K]
  (ν μ : Law Ω) (f g : Ω → I) (u v : Ω → K)
  (lightE unstableE wrong : Ω → Prop)

def spaceSize (x : Ω) := size (selected μ f g (fun y => ¬lightE y) x)

def angleSize (x : Ω) := size (selected ν u v (fun y => ¬unstableE y) x)

/-- This is exactly a product of two cardinalities. On the spatial side
all original heavy children count. On the angular side we require a stable
witness of positive tilted weight in the entire angular fibre. -/
def reciprocal (C : ℝ) : Prop :=
  ∀ x, 0 < ν.w x → ¬unstableE x → ¬wrong x →
    spaceSize μ f g lightE x * angleSize ν u v unstableE x ≤ exp C

theorem pair_logs {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hf : branching f g D) (hu : branching u v D)
    (hp : reciprocal ν μ f g u v lightE unstableE wrong C) :
    ν.ev (fun x => log (spaceSize μ f g lightE x)) +
      ν.ev (fun x => log (angleSize ν u v unstableE x)) ≤
    C + 2*D*(ν.mass unstableE + ν.mass wrong) := by
  rw [← Law.ev_add,← Law.ev_indicator, ← Law.ev_indicator,← Law.ev_add,← Law.ev_scale,
    ← ν.ev_const C, ← Law.ev_add]
  apply ν.ev_mono
  intro x hx
  have hx' : 0 < spaceSize μ f g lightE x := size_pos _
  have hy' : 0 < angleSize ν u v unstableE x := size_pos _
  by_cases he : unstableE x ∨ wrong x
  · have ha : 1 ≤ mark (unstableE x) + mark (wrong x) := by
      rcases he with e|e
      · simpa [mark,e] using mark_nonneg (wrong x)
      · simpa [mark,e] using mark_nonneg (unstableE x)
    have hl := log_le_log hx' (selected_small μ hd hf _ x)
    have hr := log_le_log hy' (selected_small ν hd hu _ x)
    rw [log_exp] at hl hr
    linarith only [hl,hr,hc,mul_le_mul_of_nonneg_left ha hd]
  · obtain ⟨h₁,h₂⟩ := not_or.mp he
    have hs := log_le_log (mul_pos hx' hy') (hp x hx h₁ h₂)
    rw [log_mul hx'.ne' hy'.ne',log_exp] at hs
    simpa [mark,h₁,h₂] using hs

theorem pair_upper (hac : ν.Dominated μ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hfg : Refines f g) (huv : Refines u v) (hf : branching f g D) (hu : branching u v D)
    (hp : reciprocal ν μ f g u v lightE unstableE wrong C) :
    increase ν f g + increase ν u v ≤
      (2*log 2 + C) + D * ν.mass lightE + 3*D * ν.mass unstableE + 2*D * ν.mass wrong := by
  have h := pair_logs ν μ f g u v lightE unstableE wrong hc hd hf hu hp
  have h₁ := increase_selected ν μ hac hd hfg hf (fun y => ¬lightE y)
  have h₂ := increase_selected ν ν (fun _ h => h) hd huv hu (fun y => ¬unstableE y)
  simp only [not_not] at h₁ h₂
  unfold spaceSize angleSize at h
  linarith only [h,h₁,h₂]

end PairedEntropy

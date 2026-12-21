import PinnedProfiles

/-! Entropy in nats for finite labels. Children include their parent labels. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] (ν μ : Law Ω)

def entropy (f : Ω → I) : ℝ := ν.ev fun x => -log (ν.massAt f x)

def increase (f : Ω → I) (g : Ω → K) : ℝ := entropy ν g - entropy ν f

def info (f : Ω → I) (g : Ω → K) (x : Ω) : ℝ :=
  -log ((ν.fibre f (f x)).massAt g x)

theorem info_nonneg (f : Ω → I) (g : Ω → K) {x : Ω} (hx : 0 < ν.w x) :
    0 ≤ info ν f g x := by
  have hq : 0 < (ν.fibre f (f x)).w x := by
    rw [ν.fibre_eq f hx rfl]
    exact div_pos hx (ν.massAt_pos f hx)
  exact neg_nonneg.mpr (log_nonpos ((ν.fibre f _).massAt_pos g hq).le (Law.mass_le_one _ _))

theorem info_eq {f : Ω → I} {g : Ω → K} (hr : Refines f g) {x : Ω} (hx : 0 < ν.w x) :
    info ν f g x = -log (ν.massAt g x) - -log (ν.massAt f x) := by
  rw [info,ν.fibre_child hr hx rfl,log_div (ν.massAt_pos g hx).ne' (ν.massAt_pos f hx).ne']
  ring

theorem increase_eq {f : Ω → I} {g : Ω → K} (hr : Refines f g) :
    increase ν f g = ν.ev (info ν f g) := by
  rw [increase,entropy,entropy,← Law.ev_sub]
  exact ν.ev_congr fun _ hx => (info_eq ν hr hx).symm

theorem increase_nonneg {f : Ω → I} {g : Ω → K} (hr : Refines f g) :
    0 ≤ increase ν f g := by
  rw [increase_eq ν hr,← ν.ev_const 0]
  exact ν.ev_mono fun _ hx => info_nonneg ν _ _ hx

theorem conditional_entropy [Fintype I] {f : Ω → I} {g : Ω → K} (hr : Refines f g) :
    increase ν f g = ν.ev (fun x => entropy (ν.fibre f (f x)) g) := by
  rw [increase_eq ν hr,← ν.ev_conditional f]
  apply ν.ev_congr
  intro x hx
  exact (ν.fibre f (f x)).ev_congr fun y hy => by
    simp only [info,(ν.in_fibre f hx hy).1]

theorem increase_sum (f : ℕ → Ω → I) (J : ℕ) :
    (∑ j ∈ range J, increase ν (f j) (f (j+1))) = increase ν (f 0) (f J) := by
  exact sum_range_sub (fun j => entropy ν (f j)) J

theorem conditional_cross [Fintype I] [Fintype K]
    (hac : ν.Dominated μ) {f : Ω → I} {g : Ω → K} (hr : Refines f g) :
    ν.ev (info μ f g) = increase ν f g + (ν.cost μ g - ν.cost μ f) := by
  rw [increase_eq ν hr, Law.cost_eq, Law.cost_eq, ← Law.ev_sub, ← Law.ev_add]
  apply ν.ev_congr
  intro x hx
  rw [info_eq μ hr (hac _ hx),info_eq ν hr hx,
    log_div (ν.massAt_pos g hx).ne' (μ.massAt_pos g (hac _ hx)).ne',
    log_div (ν.massAt_pos f hx).ne' (μ.massAt_pos f (hac _ hx)).ne']
  ring

theorem cross_lower [Fintype I] [Fintype K]
    (hac : ν.Dominated μ) {f : Ω → I} {g : Ω → K} (hr : Refines f g) :
    ν.ev (info μ f g) - ν.kl μ ≤ increase ν f g := by
  linarith only [conditional_cross ν μ hac hr, ν.cost_le μ hac g, ν.cost_nonneg μ hac f]

end PairedEntropy

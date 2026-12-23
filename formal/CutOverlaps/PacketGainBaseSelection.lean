import CutOverlaps.PacketGainCopies

/-! One fixed accuracy and one subsequence work for every subsequent
fixed refinement. Taking the sum of the two marginal entropies first
avoids extracting convergent subsequences for all individual labels. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Filter

theorem stable_accuracy (H : ℕ → ℕ → ℝ) (size : ℕ → ℕ)
    (grows : Tendsto size atTop atTop) (start : ℕ) {B δ : ℝ}
    (low : ∀ᶠ i in atTop, 0 ≤ H start i)
    (cap : ∀ c, ∀ᶠ i in atTop, H c i ≤ B * size i) (pos : 0 < δ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ d ≥ start, ∀ᶠ i in atTop, H d (j i) - H c (j i) ≤ δ * size (j i) := by
  let rates : Set ℝ := {r | ∃ c ≥ start, ∃ᶠ i in atTop, r * size i ≤ H c i}
  have live : rates.Nonempty := by
    refine ⟨0,start,le_rfl,?_⟩
    simpa only [zero_mul] using low.frequently
  have bounded : BddAbove rates := by
    refine ⟨B,?_⟩
    rintro r ⟨c,_,many⟩
    obtain ⟨i,h,hi,top⟩ := (many.and_eventually
      ((grows.eventually (eventually_gt_atTop 0)).and (cap c))).exists
    exact le_of_mul_le_mul_right (h.trans top) (Nat.cast_pos.mpr hi)
  obtain ⟨r,⟨c,large,many⟩,near⟩ := exists_lt_of_lt_csSup live
    (show sSup rates - δ < sSup rates by linarith only [pos])
  obtain ⟨j,mono,high⟩ := extraction_of_frequently_atTop many
  refine ⟨c,large,j,mono,?_⟩
  intro d ok
  have eventual : ∀ᶠ i in atTop, H d i < (r+δ) * size i := by
      by_contra fail
      have up : r+δ ∈ rates := ⟨d,ok,by simpa only [not_eventually,not_lt] using fail⟩
      linarith only [near,le_csSup bounded up]
  filter_upwards [mono.tendsto_atTop.eventually eventual] with i bound
  linarith only [bound,high i]

end DistinctPressure.PacketGain

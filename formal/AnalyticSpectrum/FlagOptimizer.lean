import AnalyticSpectrum.FlagData

/-! Normalization of the backward optimizer and the weighted discrepancy
between two laws along the flag. -/

noncomputable section

namespace AnalyticSpectrum.LabelFlag

open Finset Real

universe u

variable {I J : Type u} {q r : ℝ}

def first : {I : Type u} → {q : ℝ} → LabelFlag I q → ℝ
  | _, _, .last _ _ => 1
  | _, _, @LabelFlag.step _ _ _ _ _ r _ _ _ _ _ => r

/-- Each marginal KL is weighted by the increment in the exponent. -/
def discrepancies : {I : Type u} → {q : ℝ} → LabelFlag I q → [Fintype I] →
    (I → ℝ) → (I → ℝ) → ℝ
  | _, q, .last _ _, _, a, b => (1 - q) * KL a b
  | _, q, @LabelFlag.step _ _ _ _ _ r _ _ g _ tail, _, a, b =>
      (r - q) * KL a b + discrepancies tail (cell g a) (cell g b)

theorem first_pos (f : LabelFlag I q) : 0 < f.first := by
  cases f with
  | last => exact zero_lt_one
  | step hq hqr _ _ _ => exact hq.trans_lt hqr

theorem optimizer_cells [Fintype I] [Fintype J] [DecidableEq J]
    (hq : 0 ≤ q) (hqr : q < r) (g : I → J) (hg : Function.Surjective g)
    (tail : LabelFlag J r) {p : I → ℝ} (hp : ∀ i, 0 < p i) :
    cell g ((step hq hqr g hg tail).optimizer p) =
      tail.optimizer (cell g (powered p q r)) := by
  rw [optimizer, cell_lift (powered_cell_pos hg hp q r)]

theorem optimizer_valid (f : LabelFlag I q) :
    ∀ [Fintype I] [Nonempty I] {p : I → ℝ}, (∀ i, 0 < p i) →
      0 < f.partition p ∧ IsLaw (f.optimizer p) ∧ ∀ i, 0 < f.optimizer p i := by
  induction f with
  | @last I q _ _ =>
    intro _ _ p hp
    rw [partition, optimizer]
    exact ⟨powerSum_pos hp q, tilt_law hp q, tilt_pos hp q⟩
  | @step I J _ _ q r _ _ g hg tail ih =>
    intro _ hI p hp
    letI : Nonempty J := hI.map g
    have hP := powered_pos hp q r
    have hH := powered_cell_pos hg hp q r
    obtain ⟨hZ, hB, hb⟩ := ih hH
    rw [partition, optimizer]
    exact ⟨hZ, hB.lift hP hH, fun i => mul_pos (div_pos (hP i) (hH (g i))) (hb (g i))⟩

theorem discrepancy_bound (f : LabelFlag I q) :
    ∀ [Fintype I] {a b : I → ℝ}, IsLaw a → IsLaw b → (∀ i, 0 < b i) →
      0 ≤ f.discrepancies a b ∧
      (f.first - q) * KL a b ≤ f.discrepancies a b := by
  induction f with
  | last _ hq' =>
    intro _ a b ha hb hpos
    rw [discrepancies, first]
    exact ⟨mul_nonneg (sub_nonneg.mpr hq'.le) (KL_nonneg ha hb (fun i _ => hpos i)), le_rfl⟩
  | step _ hqr g hg _ ih =>
    intro _ a b ha hb hpos
    have hc : ∀ j, 0 < cell g b j := by
      intro j
      obtain ⟨i, rfl⟩ := hg j
      exact (hpos i).trans_le (le_own_cell g hb.nonneg i)
    have ht := (ih (ha.cells g) (hb.cells g) hc).1
    have hi := mul_nonneg (sub_nonneg.mpr hqr.le) (KL_nonneg ha hb (fun i _ => hpos i))
    rw [discrepancies, first]
    exact ⟨add_nonneg hi ht, le_add_of_nonneg_right ht⟩

end AnalyticSpectrum.LabelFlag

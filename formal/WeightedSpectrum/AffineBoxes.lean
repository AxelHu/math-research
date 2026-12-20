import WeightedSpectrum.AffineBudget

/-! Uniform cell sets for all admissible tails after a record prefix.
The resolution R is the reciprocal of the cell width. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset
open scoped Classical

theorem card_union_real {α β : Type*} [DecidableEq β] {A : Finset α} {F : α → Finset β}
    {C : ℝ} (h : ∀ a ∈ A, ((F a).card : ℝ) ≤ C) :
    ((A.biUnion F).card : ℝ) ≤ A.card * C := by
  calc
    _ ≤ ((∑ a ∈ A, (F a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun a => ((F a).card : ℝ)) C h

/-- Grid positions meeting an interval with left endpoint y and width
2r, after rescaling. -/
def boxes (y r : ℝ) : Finset ℕ :=
  Ico ⌊y⌋₊ (⌊y⌋₊ + (⌊2*r⌋₊ + 2))

theorem floor_mem_boxes {y r x : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) : ⌊y + r*x⌋₊ ∈ boxes y r := by
  obtain ⟨hx0, hx2⟩ := hx
  refine mem_Ico.mpr ⟨Nat.floor_mono (le_add_of_nonneg_right (mul_nonneg hr hx0)), ?_⟩
  apply (Nat.cast_lt (α := ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have hf := Nat.floor_le (show 0 ≤ y + r*x by positivity)
  have ht := mul_le_mul_of_nonneg_left hx2 hr
  linarith only [hf, ht, Nat.lt_floor_add_one y, Nat.lt_floor_add_one (2*r)]

theorem card_boxes {r C : ℝ} (y : ℝ) (hr : 0 ≤ r) (hr' : r ≤ C) (hC : 1 ≤ C) :
    ((boxes y r).card : ℝ) ≤ 4*C := by
  rw [boxes, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_ofNat]
  linarith only [hr', hC, Nat.floor_le (show 0 ≤ 2*r by positivity)]

namespace System
variable (S : System)

def stage (R : ℝ) (k j : ℕ) : Finset ℕ :=
  (S.starts j k).biUnion (fun y => boxes (R*y) (R*S.ratio k (k+j)))

theorem stage_mem {w v : Word} {k j : ℕ} {x R : ℝ}
    (h : Record w k j) (hw : S.Valid w) (hv : S.Valid v)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) (hR : 0 ≤ R) :
    ⌊R * S.act (w ++ v) x⌋₊ ∈ S.stage R k j := by
  have hy := (S.act_range hw (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 from
    ⟨le_rfl, by norm_num⟩)).1
  refine mem_biUnion.mpr ⟨_, S.record_mem h hw, ?_⟩
  rw [act_append, S.act_affine w (S.act v x), h.counts.1, h.counts.2, mul_add,
    ← mul_assoc]
  exact floor_mem_boxes (mul_nonneg hR hy) (mul_nonneg hR (S.ratio_pos _ _).le)
    (S.act_range hv hx)

theorem stage_card {R : ℝ} {k j h l : ℕ} (hR : 0 ≤ R) (hjl : l ≤ h)
    (hr : R * S.ratio (k+h) (k+j+l) ≤ 1) :
    ((S.stage R k j).card : ℝ) ≤ 4 * S.budget (k+h) (k+j+l) := by
  have hb := S.suffix_budget hjl hr
  have ht := S.budget_ge h l
  calc
    _ ≤ (S.starts j k).card * (4 * S.budget h l) :=
      card_union_real fun _ _ => card_boxes _ (mul_nonneg hR (S.ratio_pos _ _).le) hb ht
    _ ≤ S.budget k (k+j) * (4 * S.budget h l) :=
      mul_le_mul_of_nonneg_right (S.starts_budget _ _) (by linarith only [ht])
    _ = _ := by rw [budget_add]; ring

end System
end WeightedSpectrum.Affine

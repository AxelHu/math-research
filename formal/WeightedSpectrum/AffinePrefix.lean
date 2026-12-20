import WeightedSpectrum.AffineGaps

/-! A common finite set of translations for all record prefixes with
the given counts. Distinct paths are allowed to have the same element
of this set. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Letter Finset
open scoped Classical
variable (S : System)

/-- Extend a record prefix by one excursion and one low step.
The three entries are the old translation, the excursion translation
and the new low digit. -/
def extend (k l m : ℕ) (p : ℝ × ℝ × ℕ) : ℝ :=
  p.1 + S.ratio k (k+l) * (p.2.1 + S.ratio m m * S.letter (low p.2.2) 0)

/-- The first index is the number of record lows. The second is the
total number of pairs in the intervening excursions. -/
def starts : ℕ → ℕ → Finset ℝ
  | 0, _ => {0}
  | l+1, k => (range (k+1)).biUnion fun m =>
    ((starts l (k-m)) ×ˢ (S.grid m ×ˢ range S.d)).image (S.extend (k-m) l m)

theorem starts_card (l k : ℕ) :
    (S.starts l k).card ≤ (3*S.b)^k * (2*S.d)^l := by
  induction l generalizing k with
  | zero =>
    have := S.b_pos
    simp only [starts, card_singleton, pow_zero, mul_one]
    exact Nat.succ_le_of_lt (by positivity)
  | succ l ih =>
    rw [starts]
    refine card_biUnion_le.trans ((sum_le_sum ?_).trans (S.gap_step k l))
    intro m _
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_range]
    exact Nat.mul_le_mul (ih (k-m)) (Nat.mul_le_mul_right _ (S.grid_card m))

theorem record_mem {w : Word} {k l : ℕ} (p : Record w k l) (hw : S.Valid w) :
    S.act w 0 ∈ S.starts l k := by
  induction p with
  | nil => simp [starts]
  | @next u v k l p q i ih =>
    simp only [valid_append, valid_cons, valid_nil, valid, and_true] at hw
    rw [starts]
    apply mem_biUnion.mpr
    refine ⟨highs v, mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_cancel]
    refine mem_image.mpr ⟨(S.act u 0, S.act v 0, i),
      mem_product.mpr ⟨ih hw.1.1, mem_product.mpr
        ⟨S.dyck_grid q hw.1.2, mem_range.mpr hw.2⟩⟩, ?_⟩
    have hv : lows v = highs v := by simpa using q.counts.symm
    rw [List.append_assoc, act_append, act_append, act_cons, act_nil,
      S.act_affine u (S.act v (S.letter (low i) 0)), S.act_affine v (S.letter (low i) 0), p.counts.1, p.counts.2, hv]
    rfl

end WeightedSpectrum.Affine.System

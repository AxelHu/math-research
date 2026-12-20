import LinearRate.TwoFinite

/-! A comparison for windows starting at time zero. The scalar
recursion need not be increasing on the unit interval. From time
one the comparison value is at most 1-c, which suffices. -/

noncomputable section

namespace LinearRate.RankTwo

def flatRatio (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

def leastMass (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => leastMass c k - c * leastMass c k ^ 2

theorem flatRatio_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < flatRatio m ∧ flatRatio m < 1 := by
  have hp : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hn := zero_lt_one.trans hp
  unfold flatRatio
  exact ⟨sub_pos.mpr ((div_lt_one hn).mpr hp), sub_lt_self _ (one_div_pos.mpr hn)⟩

theorem leastMass_step {c : ℝ} (hc : 0 < c) (hu : c < 1) (k : ℕ) :
    0 < leastMass c k ∧ leastMass c k ≤ 1 := by
  induction k with
  | zero => simp [leastMass]
  | succ k ih =>
    rw [leastMass]
    have he : c * leastMass c k < 1 := (mul_le_of_le_one_right hc.le ih.2).trans_lt hu
    have hh := mul_pos ih.1 (sub_pos.mpr he)
    exact ⟨by linarith only [hh], (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))).trans ih.2⟩

theorem leastMass_bound {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    leastMass c k ≤ 1-c := by
  induction k, hk using Nat.le_induction with
  | base => simp [leastMass]
  | succ k _ ih =>
    rw [leastMass]
    exact (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))).trans ih

theorem leastMass_compare {c x x' r : ℝ} {k : ℕ}
    (hc : 0 < c) (hu : c < 1) (hk : 1 ≤ k) (hr : r ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hl : x - c * x^2 ≤ x')
    (hi : leastMass c k - x ≤ 1-r) :
    leastMass c (k+1) - x' ≤ 1-r ∧
    (leastMass c (k+1) - x' = 1-r → leastMass c k - x = 1-r) := by
  let t := 1 - c * (x + leastMass c k)
  have ht : 0 < t := by
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add hx' (leastMass_bound hc hk)) hc.le
    unfold t
    linarith only [hh, sq_pos_of_pos (sub_pos.mpr hu)]
  have ht' : t ≤ 1 := sub_le_self _ (mul_nonneg hc.le
    (add_nonneg hx (leastMass_step hc hu k).1.le))
  have hb : leastMass c (k+1) - x' ≤ (leastMass c k - x) * t := by
    rw [leastMass]
    unfold t
    linarith only [hl]
  have hh := mul_le_of_le_one_right (sub_nonneg.mpr hr) ht'
  refine ⟨(hb.trans (mul_le_mul_of_nonneg_right hi ht.le)).trans hh, fun he => ?_⟩
  exact le_antisymm hi ((mul_le_mul_iff_left₀ ht).mp (hh.trans (he.ge.trans hb)))

end LinearRate.RankTwo

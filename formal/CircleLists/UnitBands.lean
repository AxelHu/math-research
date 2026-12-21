import CircleLists.Ancestor

/-! An integer in a unit interval carries a multiscale colour.
Equal colours force a real frequency difference into the digit band
specified by the last differing quotient, including fractional parts. -/

noncomputable section
namespace CircleLists

variable {I : Type*} {m : I → ℕ} {b n : ℕ}

theorem highest (hc : ∀ i, m i < b ^ n) {i j : I} (hne : m i ≠ m j) :
    ∃ k < n, tagAt m b k i ≠ tagAt m b k j ∧
       tagAt m b (k+1) i = tagAt m b (k+1) j := by
  classical
  have ht : ∃ k, tagAt m b k i = tagAt m b k j := by
    refine ⟨n, ?_⟩
    simp only [tagAt, Nat.div_eq_of_lt (hc _)]
  have ht' : tagAt m b n i = tagAt m b n j := by
    simp only [tagAt, Nat.div_eq_of_lt (hc _)]
  have hh := Nat.find_spec ht
  have hn := Nat.find_min' ht ht'
  have hp : Nat.find ht ≠ 0 := by
    intro hz
    rw [hz] at hh
    simp only [tagAt, pow_zero, Nat.div_one] at hh
    exact hne hh
  let k := Nat.find ht - 1
  have ek : k + 1 = Nat.find ht := Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)
  have hk : k < Nat.find ht := by omega
  exact ⟨k, hk.trans_le hn, Nat.find_min ht hk, ek.symm ▸ hh⟩

/-- The frequencies have already been translated by a common integer. -/
def UnitCell (a : ℕ) (s : ℝ) : Prop := (a : ℝ) ≤ s ∧ s < (a : ℝ) + 1

theorem block_span {a b L : ℕ} {s t : ℝ} (hl : 0 < L)
    (ha : UnitCell a s) (hb : UnitCell b t) (he : a / L = b / L) :
    |s - t| ≤ (L : ℝ) := by
  have hax := Nat.mul_div_le a L
  have hbx := Nat.mul_div_le b L
  have hay := Nat.lt_mul_div_succ a hl
  have hby := Nat.lt_mul_div_succ b hl
  rw [he] at hax hay
  rw [mul_add, mul_one] at hay hby
  have hac : (a : ℝ) + 1 ≤ (b : ℝ) + L := by exact_mod_cast (show a + 1 ≤ b + L by omega)
  have hbc : (b : ℝ) + 1 ≤ (a : ℝ) + L := by exact_mod_cast (show b + 1 ≤ a + L by omega)
  exact abs_sub_le_iff.mpr
    ⟨by linarith only [hac, ha.2, hb.1], by linarith only [hbc, hb.2, ha.1]⟩

theorem residue_gap {a b L : ℕ} (hne : a < b) (he : a % L = b % L) :
    a + L ≤ b := by
  have hd : L ∣ b - a := (Nat.modEq_iff_dvd' hne.le).mp he
  have hd' := Nat.le_of_dvd (Nat.sub_pos_of_lt hne) hd
  omega

theorem gap_of_residue {a b L : ℕ} {s t : ℝ} (ha : UnitCell a s) (hb : UnitCell b t)
    (hne : a ≠ b) (he : a % L = b % L) :
    (L : ℝ) - 1 ≤ |s - t| := by
  rcases lt_or_gt_of_ne hne with hab|hba
  · have h : (a : ℝ) + L ≤ (b : ℝ) := by exact_mod_cast residue_gap hab he
    exact le_trans (by linarith only [h, ha.2, hb.1] : (L : ℝ) - 1 ≤ t - s)
      (by rw [abs_sub_comm]; exact le_abs_self _)
  · have h : (b : ℝ) + L ≤ (a : ℝ) := by exact_mod_cast residue_gap hba he.symm
    exact le_trans (by linarith only [h, hb.2, ha.1] : (L : ℝ) - 1 ≤ s - t) (le_abs_self _)

theorem digit_gap_one {a b L : ℕ} {s t : ℝ} (hl : 0 < L)
    (ha : UnitCell a s) (hb : UnitCell b t)
    (hlt : a / L < b / L) (he : (a / L) % 3 = (b / L) % 3) :
    (L : ℝ) ≤ t - s := by
  have hq := Nat.mul_le_mul_left L (residue_gap hlt he)
  rw [mul_add] at hq
  have hax := Nat.lt_mul_div_succ a hl
  rw [mul_add, mul_one] at hax
  have hbx := Nat.mul_div_le b L
  have hx : (a : ℝ) + 1 + L ≤ (b : ℝ) := by
    exact_mod_cast (show a + 1 + L ≤ b by omega)
  linarith only [hx, ha.2, hb.1]

theorem digit_gap {a b L : ℕ} {s t : ℝ} (hl : 0 < L)
    (ha : UnitCell a s) (hb : UnitCell b t) (hne : a / L ≠ b / L)
    (he : (a / L) % 3 = (b / L) % 3) :
    (L : ℝ) ≤ |s - t| := by
  rcases lt_or_gt_of_ne hne with hab|hba
  · rw [abs_sub_comm]
    exact (digit_gap_one hl ha hb hab he).trans (le_abs_self _)
  · exact (digit_gap_one hl hb ha hba he.symm).trans (le_abs_self _)

end CircleLists

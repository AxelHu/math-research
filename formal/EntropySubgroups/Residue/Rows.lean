import EntropySubgroups.Residue.Basic

/-!
# Comparing two residue classes by their distances from zero

For each representative we pair the nonnegative and negative tails of
its progression. Deleting the first pair makes every subsequent pair no
heavier than the preceding pair in any other residue class.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups.Residue

open Theta

private theorem law_antitone {s : ℝ} (hs : 0 < s) {x y : ℤ} (hxy : |x| ≤ |y|) :
    law s y ≤ law s x := by
  have h : |(x : ℝ)| ≤ |(y : ℝ)| := by exact_mod_cast hxy
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hsq
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
    (partition_pos hs).le

variable (p : ℕ) [NeZero p] {s : ℝ}

private def place (a : ZMod p) (k : ℤ) : ℤ := a.val + (p : ℤ) * k

private theorem place_injective (a : ZMod p) : Function.Injective (place p a) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  intro i j h
  exact mul_left_cancel₀ hp (add_left_cancel h)

private theorem place_sum (a : ZMod p) :
    mass p s a = ∑' k : ℤ, law s (place p a k) := by
  let f (z : ℤ) := if (z : ZMod p) = a then law s z else 0
  have hr : Function.support f ⊆ Set.range (place p a) := by
    intro z hz
    have he : (z : ZMod p) = a := of_not_not fun hne => hz (if_neg hne)
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_iff p z a).mp he
    exact ⟨k, hk.symm⟩
  refine ((place_injective p a).tsum_eq (f := f) hr).symm.trans ?_
  exact tsum_congr fun k => if_pos ((ZMod.intCast_eq_iff p _ a).mpr ⟨k,rfl⟩)

private def row (s : ℝ) (a : ZMod p) (n : ℕ) :=
  law s (place p a n) + law s (place p a (-(n + 1)))

private theorem row_hasSum (hs : 0 < s) (a : ZMod p) : HasSum (row p s a) (mass p s a) := by
  have hm : Summable (fun k : ℤ => law s (place p a k)) :=
    (law_hasSum hs).summable.comp_injective (place_injective p a)
  rw [place_sum p a]
  exact hm.hasSum.nat_add_neg_add_one

private theorem positive_step (a b : ZMod p) (n : ℕ) :
    |place p b n| ≤ |place p a (↑(n+1 : ℕ))| := by
  have hb : (b.val : ℤ) < p := by exact_mod_cast b.val_lt
  simp only [place, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  omega

private theorem negative_step (a b : ZMod p) (n : ℕ) :
    |place p b (-(↑n+1))| ≤ |place p a (-(↑(n+1 : ℕ)+1))| := by
  have ha : (a.val : ℤ) < p := by exact_mod_cast a.val_lt
  have hb : (b.val : ℤ) < p := by exact_mod_cast b.val_lt
  have hn : 0 ≤ (p : ℤ) * ↑n := by positivity
  simp only [place, Nat.cast_add, Nat.cast_one, mul_neg, mul_add, mul_one]
  rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
  omega

private theorem row_le (hs : 0 < s) (a b : ZMod p) (n : ℕ) :
    row p s a (n+1) ≤ row p s b n :=
  add_le_add (law_antitone hs (positive_step p a b n)) (law_antitone hs (negative_step p a b n))

/-- The only unpaired terms are bounded by twice the peak mass. -/
theorem mass_le_mass (hs : 0 < s) (a b : ZMod p) :
    mass p s a ≤ mass p s b + 2 / partition s := by
  have ha := (row_hasSum p hs a).summable
  have hb := (row_hasSum p hs b).summable
  have ht : Summable (fun n => row p s a (n+1)) :=
    ha.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have h := ht.tsum_le_tsum (row_le p hs a b) hb
  rw [(row_hasSum p hs b).tsum_eq] at h
  have hpeak (z : ℤ) : law s z ≤ 1 / partition s := by
    have h₀ := law_antitone hs (show |(0:ℤ)| ≤ |z| by simp)
    simpa only [law, kernel_zero] using h₀
  have hr : row p s a 0 ≤ 2 / partition s := by
    rw [show 2 / partition s = 1 / partition s + 1 / partition s by ring]
    exact add_le_add (hpeak _) (hpeak _)
  rw [← (row_hasSum p hs a).tsum_eq, ha.tsum_eq_zero_add, add_comm (mass p s b)]
  exact add_le_add hr h

/-- Averaging the comparison over all target classes gives a peak estimate
with the correct leading term even for a fixed small modulus. -/
theorem mass_upper_partition (hs : 0 < s) (a : ZMod p) :
    mass p s a ≤ 1 / (p : ℝ) + 2 / partition s := by
  have hb := sum_le_sum (s := univ) (fun b _ => mass_le_mass p hs a b)
  rw [sum_const, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, nsmul_eq_mul, (mass_isLaw p hs).2] at hb
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  exact hb

end EntropySubgroups.Residue

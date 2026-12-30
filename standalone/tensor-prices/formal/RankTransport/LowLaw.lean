module
public import RankTransport.Radial

/-!
# Exact layer probabilities, coordinate means and quadratic cost
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma massScale_pos {n : ℕ} {a : ℝ} (h : 0 ≤ a) : 0 < massScale n a :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) h)

lemma lowShape_bounds (n : ℕ) (a : ℝ) (hh : 3 ≤ pairCount n)
    (ha : (pairCount n)⁻¹ ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    0 ≤ lowShape n a k ∧ lowShape n a k ≤ 1 / massScale n a := by
  have hp : 0 < pairCount n := by linarith
  have hn : 0 ≤ a := (inv_pos.mpr hp).le.trans ha
  have hm := massScale_pos (n := n) hn
  have hu : (pairCount n)⁻¹ ≤ 1 := ha.trans ha1
  unfold lowShape
  constructor
  · apply div_nonneg _ hm.le
    unfold layerDensity
    split
    · exact zero_le_one
    · exact hn
    · exact (inv_pos.mpr hp).le
    exact le_rfl
  apply div_le_div_of_nonneg_right _ hm.le
  unfold layerDensity
  split <;> first | exact ha1 | exact hu | exact le_rfl | exact zero_le_one

lemma lowLaw_total (a : ℝ) (ha : 0 ≤ a) (hh : 0 < pairCount (Fintype.card I)) :
    ∑ x, lowLaw I a x = 1 := by
  have h := three_layers I (lowShape (Fintype.card I) a) (low_far _ _)
  unfold lowLaw radial
  rw [h]
  let n := Fintype.card I
  change 1 / massScale n a + n * (a / massScale n a) +
    pairCount n * ((pairCount n)⁻¹ / massScale n a) = 1
  have hs := massScale_pos (n := n) ha
  change 0 < pairCount n at hh
  field_simp
  unfold massScale
  ring

lemma lowLaw_coord (a : ℝ) (ha : 0 ≤ a) (hh : 0 < pairCount (Fintype.card I))
    (i : I) : meanBit (lowLaw I a) id i = oneError I i := by
  apply radial_mean
  let n := Fintype.card I
  have h := three_layers I (fun k => lowShape n a k * k) (by
    intro k hk; rw [low_far n a k hk,zero_mul])
  rw [h]
  simp only [Nat.cast_zero,mul_zero,Nat.cast_one,mul_one,Nat.cast_ofNat]
  change 0 + n * (a / massScale n a) +
    pairCount n * ((pairCount n)⁻¹ / massScale n a * 2) = 1
  have hs := massScale_pos (n := n) ha
  change 0 < pairCount n at hh
  field_simp
  unfold massScale
  ring

lemma lowLaw_decreases (a : ℝ) (hh : 0 < pairCount (Fintype.card I))
    (ha : (pairCount (Fintype.card I))⁻¹ ≤ a) (ha1 : a ≤ 1) :
    descending (lowLaw I a) := by
  have hp := massScale_pos (n := Fintype.card I) ((inv_pos.mpr hh).le.trans ha)
  exact fun i x hi => radial_descending _ (fun k =>
    div_le_div_of_nonneg_right (layer_mono _ _ hh ha ha1 k) hp.le) i x hi

lemma lowLaw_energy (a : ℝ) (ha : 0 ≤ a) (hh : 0 < pairCount (Fintype.card I))
    (he : 2 * a = 1 + (pairCount (Fintype.card I))⁻¹) :
    ∑ x, lowLaw I a x ^ 2 = a / massScale (Fintype.card I) a := by
  let n := Fintype.card I
  have h := three_layers I (fun k => lowShape n a k ^ 2) (by
    intro k hk; rw [low_far n a k hk]; norm_num)
  unfold lowLaw radial
  rw [h]
  change (1 / massScale n a)^2 + n * (a / massScale n a)^2 +
    pairCount n * ((pairCount n)⁻¹ / massScale n a)^2 = a / massScale n a
  have hs := massScale_pos (n := n) ha
  change 0 < pairCount n at hh
  change 2 * a = 1 + (pairCount n)⁻¹ at he
  field_simp at he ⊢
  unfold massScale
  linarith

end
end PhasePrices.RankTransport

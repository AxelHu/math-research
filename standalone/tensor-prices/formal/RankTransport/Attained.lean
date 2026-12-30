module
public import RankTransport.LowLaw

/-!
# Attainment in characteristic two at the two forward endpoints
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def balanceTwo (n : ℕ) := (1 + (pairCount n)⁻¹) / 2

lemma balance_range (n : ℕ) (hn : 3 ≤ n) :
    (pairCount n)⁻¹ ≤ balanceTwo n ∧ balanceTwo n ≤ 1 := by
  have hp : 1 ≤ pairCount n := by linarith [three_pairs n hn]
  have he := inv_le_one_of_one_le₀ hp
  unfold balanceTwo
  constructor <;> linarith

omit [DecidableEq I] in
lemma low_inf (hI : 3 ≤ Fintype.card I) :
    capBudget (lowLaw I 1) (binary (halfMass I)) (evenInf (Fintype.card I)) := by
  let n := Fintype.card I
  have hh := three_pairs n hI
  have hr := inv_le_one_of_one_le₀ (by linarith : 1 ≤ pairCount n)
  unfold evenInf
  refine ⟨by positivity, fun x => ?_⟩
  rw [binary_half]
  have he : lowLaw I 1 x ≤ 1 / massScale n 1 :=
    (lowShape_bounds n 1 hh hr le_rfl (ones x).card).2
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  change (1/2 : ℝ)^n * (n + 2) * (1 / massScale n 1) = _
  unfold massScale
  rw [mul_one,add_comm (2 : ℝ),mul_assoc,mul_one_div,div_self (by positivity),mul_one]

lemma low_two (hI : 3 ≤ Fintype.card I) :
    quadraticBudget (lowLaw I (balanceTwo (Fintype.card I))) (binary (halfMass I))
      (evenTwo (Fintype.card I)) := by
  let n := Fintype.card I
  let a := balanceTwo n
  have hh : 0 < pairCount n := by linarith [three_pairs n hI]
  have ha : 0 < a := (inv_pos.mpr hh).trans_le (balance_range n hI).1
  have he : 2*a = 1+(pairCount n)⁻¹ := by unfold a balanceTwo; ring
  have hs := massScale_pos (n := n) ha.le
  let b := (1/2 : ℝ)^n
  have hb : 0 < b := by unfold b; positivity
  have heq : evenTwo n * (a / massScale n a / b) = 1 := by
    have hh' : 0 < pairCount n + 1 := by linarith
    change b * ((n : ℝ) + 4 * pairCount n / (pairCount n + 1)) * _ = _
    field_simp at he ⊢
    unfold massScale
    linarith
  have hz : 0 ≤ evenTwo n := by unfold evenTwo; positivity
  refine ⟨hz, fun x => lowLaw I a x / b, ?_,?_⟩
  · intro x
    rw [binary_half]
    exact (mul_div_cancel₀ _ hb.ne').symm
  have hs2 (x) : binary (halfMass I) x * (lowLaw I a x / b)^2 = lowLaw I a x ^ 2 / b := by
    rw [binary_half]
    change b * _ = _
    field_simp
  simp only [hs2,← sum_div,lowLaw_energy a ha.le hh he]
  exact heq.le

theorem low_profile (K I : Type*) [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    (hI : 3 ≤ Fintype.card I) (a : ℝ) (ha : (pairCount (Fintype.card I))⁻¹ ≤ a)
    (ha1 : a ≤ 1) :
    ∃ (hn : ∀ x, 0 ≤ lowLaw I a x) (h1 : ∑ x, lowLaw I a x = 1),
      (halfCube K (lowLaw I a) hn h1).atProfile (oneError I) (halfMass I) := by
  have hh := three_pairs _ hI
  have hp : 0 < pairCount (Fintype.card I) := by linarith
  have hn (x) : 0 ≤ lowLaw I a x := (lowShape_bounds _ _ hh ha ha1 (ones x).card).1
  have h := (inv_pos.mpr hp).le.trans ha
  refine ⟨hn,lowLaw_total a h hp,?_⟩
  intro p t _ _ _
  rw [halfCube_matrix]
  exact full_rank_cube (K := K) _ hn (lowLaw_decreases a hp ha ha1) _ _ (lowLaw_coord a h hp) _ _

end
end PhasePrices.RankTransport

module

public import NormWires.Incidence

@[expose] public section

/-!
# Counting the surviving coefficients

There are 2^k − 2 probes for a proper support of size k and one fewer
for the full support. After charging one unit for the original witness
the resulting Lipschitz budget is 3^m − 2·2^m + 1.
-/

noncomputable section

namespace NormWires

open Finset

/-- Uniform normalization after cancelling the redundant terms. -/
def budget (m : ℕ) : ℝ := 3^m - 2 * 2^m + 1

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Only sets of at least two participants represent shared labels. -/
def supports (I : Type*) [Fintype I] : Finset (Finset I) :=
  (univ : Finset I).powerset.filter fun S => 2 ≤ S.card

omit [DecidableEq I] in
theorem mem_supports {S : Finset I} : S ∈ supports I ↔ 2 ≤ S.card := by
  simp [supports]

theorem probes_card {S : Finset I} (hs : 2 ≤ S.card) :
    ((probes S).card : ℝ) =
      2^S.card - 2 - (if S = univ then 1 else 0) := by
  have hn := card_pos.mp (show 0 < S.card by omega)
  let A := (S.powerset.erase ∅).erase (pivot S)
  have hcard : A.card + 1 + 1 = 2^S.card := by
    rw [show A.card + 1 = (S.powerset.erase ∅).card from card_erase_add_one (pivot_mem hn),
      card_erase_add_one (mem_powerset.mpr (empty_subset S)),card_powerset]
  have hreal : (A.card : ℝ) + 1 + 1 = 2^S.card := by exact_mod_cast hcard
  change ((A.erase univ).card : ℝ) = _
  by_cases he : S = univ
  · have hm : univ ∈ A := by
      have hf : univ ≠ pivot S := by
        intro h
        have hc := pivot_card hn
        rw [← h,← he] at hc
        omega
      exact mem_erase.mpr ⟨hf,mem_erase.mpr ⟨he ▸ hn.ne_empty,
        mem_powerset.mpr (univ_subset_iff.mpr he)⟩⟩
    have hg : ((A.erase univ).card : ℝ) + 1 = A.card := by
      exact_mod_cast card_erase_add_one hm
    rw [ite_eq_left he]
    linarith only [hreal,hg]
  have hm : univ ∉ A := fun h =>
    he (univ_subset_iff.mp (mem_powerset.mp (mem_erase.mp (mem_erase.mp h).2).2))
  rw [erase_eq_of_notMem hm,ite_eq_right he]
  linarith only [hreal]

omit [Fintype I] in
theorem sum_two_pow (U : Finset I) :
    (∑ S ∈ U.powerset, (2 : ℝ)^S.card) = 3^U.card := by
  have he := prod_add (fun _ => (2 : ℝ)) (fun _ => 1) U
  norm_num [prod_const] at he
  exact he.symm

theorem cost_formula (hm : 2 ≤ Fintype.card I) (S : Finset I) :
    (if 2 ≤ S.card then ((probes S).card : ℝ) else 0) =
      2^S.card - 2 + (if S = ∅ then 1 else 0) - (if S = univ then 1 else 0) := by
  have hu : 2 ≤ (univ : Finset I).card := by simpa using hm
  by_cases hs : 2 ≤ S.card
  · have hn := card_pos.mp (show 0 < S.card by omega)
    rw [ite_eq_left hs,probes_card hs,ite_eq_right hn.ne_empty,add_zero]
  have he : S ≠ univ := fun h => hs (h.symm ▸ hu)
  rw [ite_eq_right hs,ite_eq_right he]
  by_cases hz : S.card = 0
  · norm_num [card_eq_zero.mp hz]
  have hone : S.card = 1 := by omega
  rw [ite_eq_right (mt card_eq_zero.mpr hz),hone]
  norm_num

theorem sum_probes (hm : 2 ≤ Fintype.card I) :
    (∑ S ∈ supports I, ((probes S).card : ℝ)) =
      3^Fintype.card I - 2 * 2^Fintype.card I := by
  rw [supports,sum_filter]
  simp only [cost_formula hm,sum_sub_distrib,sum_add_distrib,sum_two_pow,sum_const,nsmul_eq_mul,
    card_powerset,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',mem_powerset,
    empty_subset,ite_true,Subset.rfl,card_univ]
  ring

theorem budget_eq (hm : 2 ≤ Fintype.card I) :
    budget (Fintype.card I) = 1 + ∑ S ∈ supports I, ((probes S).card : ℝ) := by
  rw [sum_probes hm,budget,add_comm]

theorem budget_pos (hm : 2 ≤ Fintype.card I) : 0 < budget (Fintype.card I) := by
  rw [budget_eq hm]
  positivity

theorem budget_le (m : ℕ) : budget m ≤ 3^m - 2 * (m : ℝ) := by
  have hp : (m : ℝ) + 1 ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  unfold budget
  linarith only [hp]

end NormWires

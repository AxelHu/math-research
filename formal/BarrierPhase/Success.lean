import BarrierPhase.Law

/-!
# Probability of at least one successful continuation

These deterministic inequalities are applied after conditioning on
the entire displacement vector. Independence is only used between
the subtrees born from its entries.
-/

namespace BarrierPhase

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

def success (p : ι → ℝ) := 1 - ∏ i, (1-p i)

def Valid (p : ι → ℝ) := ∀ i, 0 ≤ p i ∧ p i ≤ 1

theorem Valid.bounds (hp : Valid p) : 0 ≤ success p ∧ success p ≤ 1 := by
  have h₀ (i : ι) (_ : i ∈ univ) : 0 ≤ 1-p i := sub_nonneg.mpr (hp i).2
  exact ⟨sub_nonneg.mpr (prod_le_one h₀ fun i _ ↦ sub_le_self _ (hp i).1),
    sub_le_self _ (prod_nonneg h₀)⟩

theorem Valid.mono (hq : Valid q) (h : ∀ i, p i ≤ q i) : success p ≤ success q :=
  sub_le_sub_left (prod_le_prod (fun i _ ↦ sub_nonneg.mpr (hq i).2)
    (fun i _ ↦ sub_le_sub_left (h i) _)) _

theorem Valid.single (hp : Valid p) (i : ι) : p i ≤ success p := by
  have h := prod_le_prod_of_subset_of_le_one (f := fun j ↦ 1-p j)
    (subset_univ ({i} : Finset ι)) (fun j _ ↦ sub_nonneg.mpr (hp j).2)
    (fun j _ _ ↦ sub_le_self _ (hp j).1)
  rw [prod_singleton] at h
  rw [success]
  linarith

omit [Fintype ι] in
private theorem loss (hp : Valid p) (s : Finset ι) :
    0 ≤ (∑ i ∈ s, p i) - (1-∏ i ∈ s, (1-p i)) ∧
    (∑ i ∈ s, p i) - (1-∏ i ∈ s, (1-p i)) ≤ (∑ i ∈ s, p i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hu : 0 ≤ 1-∏ j ∈ s, (1-p j) := sub_nonneg.mpr
      (prod_le_one (fun j _ ↦ sub_nonneg.mpr (hp j).2)
        fun j _ ↦ sub_le_self _ (hp j).1)
    have hs : 0 ≤ ∑ j ∈ s, p j := sum_nonneg fun j _ ↦ (hp j).1
    rw [sum_insert hi,prod_insert hi]
    constructor
    · linarith only [ih.1,mul_nonneg (hp i).1 hu]
    · linarith only [ih.2,mul_nonneg (hp i).1 ih.1,mul_nonneg (hp i).1 hs,sq_nonneg (p i)]

theorem Valid.upper (hp : Valid p) : success p ≤ ∑ i, p i :=
  sub_nonneg.mp (loss hp univ).1

theorem Valid.lower (hp : Valid p) :
    ∑ i, (p i - (Fintype.card ι:ℝ)*p i^2) ≤ success p := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ)) p
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [sum_sub_distrib,← Finset.mul_sum,success]
  linarith [(loss hp univ).2]

end

end BarrierPhase

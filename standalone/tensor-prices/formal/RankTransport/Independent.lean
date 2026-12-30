module
public import RankTransport.Fair

/-!
# The activated projection bound with arbitrary independent input alphabets
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I J K : Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]

lemma full_pair {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hn : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (a b : α) (ha : 1/2 ≤ p a) (hb : 1/2 ≤ p b) (hd : a ≠ b) :
    ∀ x, p x = pairWeight a b (1/2) x := by
  have h := pair_le a b (1/2) p hn ha hb hd
  have ht : (∑ x, pairWeight a b (1/2) x) = ∑ x, p x := by
    rw [pair_mass,h1]
    norm_num
  exact fun x => ((sum_eq_sum_iff_of_le (fun x _ => h x)).mp ht x (mem_univ _)).symm

variable {Y : J → Type*} [∀ j, Fintype (Y j)]

omit [Fintype I] [DecidableEq I] in
lemma shared_direction (P : (j : J) → Y j → ℝ) (f : (j : J) → Y j → I → K)
    (hn : ∀ j y, 0 ≤ P j y) (h1 : ∀ j, ∑ y, P j y = 1)
    {j k : J} (he : j = k) (a b : Y j) (c d : Y k)
    (ha : 1/2 ≤ P j a) (hb : 1/2 ≤ P j b) (hab : a ≠ b)
    (hc : 1/2 ≤ P k c) (hd : 1/2 ≤ P k d) (hcd : c ≠ d) :
    f j b - f j a = f k d - f k c := by
  subst k
  have h (x : Y j) (hx : 1/2 ≤ P j x) : x = a ∨ x = b := by
    by_contra! ho
    rw [full_pair _ (hn j) (h1 j) _ _ ha hb hab] at hx
    norm_num [pairWeight,ho.1.symm,ho.2.symm] at hx
  rcases h c hc with rfl|rfl <;> rcases h d hd with rfl|rfl
  · exact False.elim (hcd rfl)
  · rfl
  · funext i
    simp only [Pi.sub_apply,CharTwo.sub_eq_add,add_comm]
  · exact False.elim (hcd rfl)

variable [Fintype K]

lemma paired_upper {Y' : I → Type*} [∀ i, Fintype (Y' i)] (P : (i : I) → Y' i → ℝ) (f : (i : I) → Y' i → I → K)
    (u v : (i : I) → Y' i)
    (hn : ∀ i y, 0 ≤ P i y) (h1 : ∀ i, ∑ y, P i y = 1)
    (hu : ∀ i, 1/2 ≤ P i (u i)) (hv : ∀ i, 1/2 ≤ P i (v i)) (hd : ∀ i, u i ≠ v i)
    (hi : LinearIndependent K (fun i => f i (v i) - f i (u i)))
    (d : I → K) (F : (I → Bool) → ℝ) (hF : smaller F) :
    (∑ x : (i : I) → Y' i, (∏ i, P i (x i)) * F (failed (d + ∑ i, f i (x i)))) ≤ fairAverage F := by
  let A := Matrix.of fun i j => f j (v j) i - f j (u j) i
  have hA : LinearIndependent K A.col := hi
  have hP := fun i => full_pair (P i) (hn i) (h1 i) (u i) (v i) (hu i) (hv i) (hd i)
  let D := d + ∑ j, f j (u j)
  have he (x : I → Bool) : d + (∑ i, f i (if x i then v i else u i)) = offset A D x := by
    funext i
    simp only [offset,D,Pi.add_apply,Finset.sum_apply,add_assoc]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases h : x j <;> simp [A]
  simp only [hP]
  rw [sum_pairs u v (fun _ => 1/2) (fun x => F (failed (d + ∑ i, f i (x i))))]
  simp only [he,prod_const,card_univ,fairAverage]
  exact mul_le_mul_of_nonneg_left (fair_test _ hA _ _ hF) (by positivity)

variable [Fintype J] [DecidableEq J]

lemma independent_fair_upper (P : (j : J) → Y j → ℝ) (f : (j : J) → Y j → I → K)
    (σ : I → J) (u v : (i : I) → Y (σ i))
    (hn : ∀ j y, 0 ≤ P j y) (h1 : ∀ j, ∑ y, P j y = 1)
    (hu : ∀ i, 1/2 ≤ P (σ i) (u i)) (hv : ∀ i, 1/2 ≤ P (σ i) (v i))
    (hd : ∀ i, u i ≠ v i)
    (hi : LinearIndependent K (fun i => f (σ i) (v i) - f (σ i) (u i)))
    (d : I → K) (F : (I → Bool) → ℝ) (hF : smaller F) :
    (∑ x, massAt P x * F (failed (d + ∑ i, f i (x i)))) ≤ fairAverage F := by
  have hs : Function.Injective σ := by
    intro i j h
    exact hi.injective (shared_direction P f hn h1 h _ _ _ _ (hu i) (hv i) (hd i)
      (hu j) (hv j) (hd j))
  rw [sum_with_background σ hs P f d (fun z => F (failed z))]
  let Q (j : Outside σ) := P j.val
  have ht := massAt_total Q (fun j => h1 j.val)
  refine le_trans ?_ (show (∑ y, massAt Q y * fairAverage F) = fairAverage F by
    rw [← sum_mul,ht,one_mul]).le
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
    (massAt_pos Q (fun j => hn j.val) y)
  exact paired_upper (fun i => P (σ i)) (fun i => f (σ i)) u v
    (fun i => hn (σ i)) (fun i => h1 (σ i)) hu hv hd hi _ F hF

end
end PhasePrices.RankTransport

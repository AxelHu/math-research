module
public import SquareRepair.CoinTest

/-!
# Independent two-point extractions

The inactive coordinates carry unnormalised residual weights. Thus the
argument also covers probability one of activating an individual coin.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

/-- The mass supplied by a fair pair of atoms at one site. -/
def pairWeight {α : Type*} [DecidableEq α] (u v : α) (s : ℝ) (y : α) :=
  ∑ b : Bool, if (if b then v else u) = y then s else 0

lemma pair_mass {α : Type*} [DecidableEq α] [Fintype α] (u v : α) (s : ℝ) :
    ∑ y, pairWeight u v s y = 2 * s := by
  unfold pairWeight
  rw [sum_comm]
  simp [two_mul]

lemma pair_le {α : Type*} [DecidableEq α] (u v : α) (s : ℝ) (p : α → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hu : s ≤ p u) (hv : s ≤ p v) (hne : u ≠ v)
    (y : α) : pairWeight u v s y ≤ p y := by
  rw [pairWeight, Fintype.sum_bool]
  by_cases h : u = y
  · subst y; simpa [hne.symm] using hu
  by_cases g : v = y
  · subst y; simpa [h] using hv
  simpa [h,g] using hp y

variable [∀ i, DecidableEq (X i)]

lemma sum_pairs (u v : (i : I) → X i) (s : I → ℝ) (F : ((i : I) → X i) → ℝ) :
    (∑ y, (∏ i, pairWeight (u i) (v i) (s i) (y i)) * F y) =
      (∏ i, s i) * ∑ b : I → Bool, F (fun i => if b i then v i else u i) := by
  simp only [pairWeight, Fintype.prod_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  let t : (i : I) → X i := fun i => if b i then v i else u i
  have he (y : (i : I) → X i) : (∀ i ∈ univ, t i = y i) ↔ t = y :=
    ⟨fun h => funext fun i => h i (mem_univ _), fun h i _ => congrFun h i⟩
  change (∑ y, (∏ i, if t i = y i then s i else 0) * F y) = _
  simp only [prod_ite_zero, he, ite_mul, zero_mul, Fintype.sum_ite_eq]
  rfl

/-- Recombine active and inactive coordinates. -/
def combine (S : Finset I) (x : (i : S) → X i) (y : (i : {i // i ∉ S}) → X i) :
    (i : I) → X i :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) X).symm (x, y)

lemma split_prod (S : Finset I) (f g : I → ℝ) :
    (∏ i ∈ S, f i) * ∏ i ∈ univ \ S, g i =
      (∏ i : S, f i) * ∏ i : {i // i ∉ S}, g i := by
  congr 1
  · exact prod_subtype S (by simp) f
  · exact prod_subtype (univ \ S) (by simp) g

omit [∀ i, DecidableEq (X i)] in
lemma split_weight (S : Finset I) (p q : (i : I) → X i → ℝ)
    (F : ((i : I) → X i) → ℝ) :
    (∑ z, ((∏ i ∈ S, p i (z i)) * ∏ i ∈ univ \ S, q i (z i)) * F z) =
      ∑ y : (i : {i // i ∉ S}) → X i, (∏ i : {i // i ∉ S}, q i (y i)) *
        ∑ x : (i : S) → X i, (∏ i : S, p i (x i)) * F (combine S x y) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) X
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [split_prod]
  have ha (i : S) : e.symm (x,y) i = x i :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) i
  have hb (i : {i // i ∉ S}) : e.symm (x,y) i = y i :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (x,y))) i
  simp only [ha, hb]
  rw [mul_left_comm, ← mul_assoc]
  rfl

/-- Product averaging principle for any test for which all subcubes obey
the same exponential estimate. No restrictions on inactive values. -/
theorem mixture_bound (u v : (i : I) → X i)
    (s : I → ℝ) (P : (i : I) → X i → ℝ) (F : ((i : I) → X i) → ℝ) (c : ℝ)
    (hp : ∀ i y, 0 ≤ P i y) (hP : ∀ i, ∑ y, P i y = 1)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ P i (u i))
    (hv : ∀ i, s i ≤ P i (v i)) (hne : ∀ i, u i ≠ v i)
    (hc : ∀ (S : Finset I) (y : (i : {i // i ∉ S}) → X i),
      (∑ b : S → Bool, F (combine S (fun i => if b i then v i else u i) y))
        ≤ c ^ S.card) :
    (∑ z, (∏ i, P i (z i)) * F z) ≤ ∏ i, (c * s i + (1 - 2 * s i)) := by
  let A (i : I) := pairWeight (u i) (v i) (s i)
  let Q (i : I) (a : X i) := P i a - A i a
  have hQ (i : I) (a : X i) : 0 ≤ Q i a :=
    sub_nonneg.mpr (pair_le _ _ _ _ (hp i) (hu i) (hv i) (hne i) a)
  have hmass (i : I) : ∑ y, Q i y = 1 - 2 * s i := by
    simp only [Q, sum_sub_distrib, hP, A, pair_mass]
  have hh (i : I) (a : X i) : P i a = A i a + Q i a := by unfold Q; ring
  simp only [hh, prod_add, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [split_weight S A Q, split_prod S]
  have hsum : (∏ i : {i // i ∉ S}, (1 - 2 * s i)) =
      ∑ y : (i : {i // i ∉ S}) → X i, ∏ i : {i // i ∉ S}, Q i (y i) := by
    simp only [← hmass, Fintype.prod_sum]
  rw [hsum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm _ (∏ i : {i // i ∉ S}, Q i (y i))]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun i _ => hQ i _))
  unfold A
  rw [sum_pairs (X := fun i : S => X i) (fun i => u i) (fun i => v i)
    (fun i => s i) (fun x => F (combine S x y)), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_coe, mul_comm (c ^ _)]
  refine mul_le_mul_of_nonneg_left (hc S y) ?_
  exact prod_nonneg (fun i _ => hs i)

end
end PhasePrices.SquareRepair

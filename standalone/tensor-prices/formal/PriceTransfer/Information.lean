module
public import PriceTransfer.Convolution

@[expose] public section

/-!
# Product sums on an affine fibre with two information sets

Only injectivity on the given fibre is needed. The estimate is valid
for non-linear codes as well. The last theorem uses it to control the
shifted Hellinger affinity of two projected product laws.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]

/-- Projection to these slots distinguishes all elements of a fibre. -/
def Information (S : Finset (I → W)) (B : Finset I) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ B, x i = y i) → x = y

omit [Fintype I] in
lemma Information.square_sum {S : Finset (I → W)} {B : Finset I}
    (h : Information S B) (u : I → W → ℝ) :
    ∑ x ∈ S, (∏ i ∈ B, u i (x i)) ^ 2 ≤ ∏ i ∈ B, ∑ t, (u i t) ^ 2 := by
  classical
  let r (x : I → W) (i : B) := x i
  have hi : Set.InjOn r (↑S) := by
    intro x hx y hy he
    exact h x hx y hy fun i hi => congrFun he ⟨i, hi⟩
  let g (x : B → W) := ∏ i : B, u i (x i) ^ 2
  have he (x : I → W) : (∏ i ∈ B, u i (x i)) ^ 2 = g (r x) := by
    rw [← prod_pow, ← B.prod_attach]
    rfl
  simp_rw [he]
  rw [← sum_image hi]
  refine (sum_le_univ_sum_of_nonneg (fun x => show 0 ≤ g x from
    prod_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [← B.prod_attach]
  exact le_of_eq (Fintype.prod_sum (fun (i : B) (t : W) => (u i t) ^ 2)).symm

theorem two_info {S : Finset (I → W)} {A B : Finset I}
    (ha : Information S A) (hb : Information S B) (hd : Disjoint A B)
    (u : I → W → ℝ) (h0 : ∀ i t, 0 ≤ u i t) (h1 : ∀ i t, u i t ≤ 1)
    (C : ℝ) (hc : 0 ≤ C)
    (hA : ∏ i ∈ A, ∑ t, (u i t) ^ 2 ≤ C)
    (hB : ∏ i ∈ B, ∑ t, (u i t) ^ 2 ≤ C) :
    ∑ x ∈ S, ∏ i, u i (x i) ≤ C := by
  calc
    _ ≤ ∑ x ∈ S, (∏ i ∈ A, u i (x i)) * ∏ i ∈ B, u i (x i) := by
      apply sum_le_sum
      intro x _
      rw [← prod_union hd]
      exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
        (fun i _ => h0 i _) (fun i _ _ => h1 i _)
    _ ≤ C := by
      apply le_of_sq_le_sq _ hc
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      rw [sq C]
      exact mul_le_mul ((ha.square_sum u).trans hA) ((hb.square_sum u).trans hB)
        (sum_nonneg fun _ _ => sq_nonneg _) hc

variable [AddCommGroup W] [DecidableEq W]

/-- The weight of a list of slot frequencies. -/
def weight (x : I → W) : ℝ := ∑ i, if x i = 0 then (0 : ℝ) else 1

def peak (t : ℝ) (x : W) := if x = 0 then 1 else t

omit [Fintype I] [DecidableEq I] in
lemma peak_cost (t : ℝ) (B : Finset I) :
    ∏ _i ∈ B, ∑ x : W, peak t x ^ 2 ≤
      Real.exp (B.card * (Fintype.card W : ℝ) * t ^ 2) := by
  have hp : ∑ x : W, peak t x ^ 2 ≤ Real.exp ((Fintype.card W : ℝ) * t ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← sum_erase_add _ _ (mem_univ 0), show peak t (0 : W) = 1 by simp [peak], one_pow]
    gcongr
    calc
      _ = ∑ _x ∈ (univ : Finset W).erase 0, t ^ 2 := sum_congr rfl fun x hx => by
        rw [peak, ite_eq_right (mem_erase.mp hx).1]
      _ ≤ ∑ _x : W, t ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = _ := by simp
  rw [prod_const, mul_assoc, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hp _

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- A quantitative affinity bound with no hidden constant. -/
theorem product_affinity (p : (I → W) →+ G) (a b : I → W → ℝ)
    (h0a : ∀ i t, 0 ≤ a i t) (h0b : ∀ i t, 0 ≤ b i t)
    (ha : ∀ i, ∑ t, a i t ^ 2 ≤ 1) (hb : ∀ i, ∑ t, b i t ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : Real.exp 1 * (2 * ε) ≤ 1)
    (ha' : ∀ i, ∑ t ∈ univ.erase 0, a i t ^ 2 ≤ ε ^ 2)
    (hb' : ∀ i, ∑ t ∈ univ.erase 0, b i t ^ 2 ≤ ε ^ 2)
    (v : G) (d : ℝ) (hd : ∀ x, p x = v → d ≤ weight x)
    {A B : Finset I} (hA : Information (univ.filter (fun x => p x = v)) A)
    (hB : Information (univ.filter (fun x => p x = v)) B) (hab : Disjoint A B)
    (he : A.card = B.card) :
    Real.exp d * affinity p p (fun x => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) v ≤
      Real.exp (A.card * (Fintype.card W : ℝ) * (Real.exp 1 * (2 * ε)) ^ 2) := by
  let t := Real.exp 1 * (2 * ε)
  refine (mul_le_mul_of_nonneg_left (affinity_le p _ _
    (fun x => prod_nonneg fun i _ => h0a i _) (fun x => prod_nonneg fun i _ => h0b i _) v)
    (Real.exp_pos _).le).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (two_info hA hB hab (fun _ => peak t)
    (fun _ x => by unfold peak t; split <;> positivity)
    (fun _ x => by unfold peak; split; exact le_rfl; exact hε')
    _ (Real.exp_pos _).le (peak_cost _ _) (he.symm ▸ peak_cost t B))
  apply sum_le_sum
  intro x hx
  have hn i : 0 ≤ conv (a i) (b i) (x i) :=
    sum_nonneg fun _ _ => mul_nonneg (h0a i _) (h0b i _)
  rw [conv_prod]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hd x (mem_filter.mp hx).2))
    (prod_nonneg fun i _ => hn i)).trans ?_
  rw [weight, Real.exp_sum, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le (hn i))
  intro i _
  by_cases h : x i = 0
  · simpa [h, peak] using conv_one (a i) (b i) (ha i) (hb i) (x i)
  · simp only [peak, ite_eq_right h]
    exact mul_le_mul_of_nonneg_left
      (conv_nonzero _ _ (ha i) (hb i) (ha' i) (hb' i) hε h) (Real.exp_pos _).le

end
end PhasePrices.Transfer

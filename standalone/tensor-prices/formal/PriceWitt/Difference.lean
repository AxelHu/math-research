module

public import PriceWitt.Edge
public import PriceDescent.Path

/-! Polarizing products of additive maps as sums over surjective assignments. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]
variable {G : Type*} [AddCommGroup G]

omit [Fintype J] in
private theorem prod_pt (x : J → G) (s : Finset J) :
    ∏ j ∈ s, pt ℤ (x j) = pt ℤ (∑ j ∈ s, x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, pt_sum]

private theorem cube (f : G → K) (x : J → G) :
    eval f (∏ j, step ℤ (x j)) =
      ∑ s ∈ (univ : Finset J).powerset, (-1 : K) ^ s.card *
        f (∑ j ∈ univ \ s, x j) := by
  unfold step
  rw [Finset.prod_sub, map_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_const_one, mul_one, prod_pt]
  have h : (-1 : Table ℤ G) ^ s.card * pt ℤ (∑ j ∈ univ \ s, x j) =
      ((-1 : ℤ) ^ s.card) • pt ℤ (∑ j ∈ univ \ s, x j) := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [h, map_smul, eval_pt, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem avoid (u : I → J) (v : I → K) (s : Finset J) :
    (∏ i, if u i ∈ univ \ s then v i else 0) =
      (∏ j ∈ s, if ∃ i, u i = j then (0 : K) else 1) * ∏ i, v i := by
  by_cases hs : ∀ i, u i ∉ s
  · have h (j : J) (hj : j ∈ s) : ¬ ∃ i, u i = j := by
      rintro ⟨i,rfl⟩
      exact hs i hj
    rw [prod_ite_of_true (fun i _ => mem_sdiff.mpr ⟨mem_univ _,hs i⟩),
      prod_eq_one (fun j hj => ite_eq_right (h j hj)), one_mul]
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  have hz : (∏ j ∈ s, if ∃ t, u t = j then (0 : K) else 1) = 0 := by
    exact prod_eq_zero hi (by simp)
  rw [prod_eq_zero (mem_univ i) (by simp [hi]), hz, zero_mul]

private theorem onto_scalar (u : I → J) :
    (∑ s ∈ (univ : Finset J).powerset, (-1 : K) ^ s.card *
      (∏ j ∈ s, if ∃ i, u i = j then (0 : K) else 1)) =
      if Function.Surjective u then 1 else 0 := by
  have he := Finset.prod_sub (fun _ : J => (1 : K))
    (fun j => if ∃ i, u i = j then (0 : K) else 1) univ
  simp only [prod_const_one, mul_one] at he
  rw [← he]
  by_cases hs : Function.Surjective u
  · rw [ite_eq_left hs]
    exact prod_eq_one (fun j _ => by rw [ite_eq_left (hs j), sub_zero])
  rw [ite_eq_right hs]
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- The integral difference of a product of additive maps has one term
per surjective assignment of the factors to its slots. -/
theorem difference_product (l : I → G →+ K) (x : J → G) :
    eval (fun y => ∏ i, l i y) (∏ j, step ℤ (x j)) =
      ∑ u : I → J with Function.Surjective u, ∏ i, l i (x (u i)) := by
  rw [cube]
  have h (s : Finset J) : (∏ i, l i (∑ j ∈ univ \ s, x j)) =
      ∑ u : I → J, (∏ j ∈ s, if ∃ i, u i = j then (0 : K) else 1) *
        ∏ i, l i (x (u i)) := by
    have hs (i : I) : l i (∑ j ∈ univ \ s, x j) =
        ∑ j, if j ∈ univ \ s then l i (x j) else 0 := by
      rw [map_sum, sum_ite_mem, univ_inter]
    simp_rw [hs]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun u _ => avoid u (fun i => l i (x (u i))) s
  simp_rw [h, Finset.mul_sum, ← mul_assoc]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro u _
  rw [← sum_mul, onto_scalar]
  split <;> simp

end PhasePrices.Witt.Path

module

public import PriceWitt.Matching
public import PriceDescent.Polarization

/-! A product in several slots is determined by its total number of
Frobenius letters and the individual slot characters. The numbers of
letters in corresponding slots need not agree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
open PhasePrices.Witt

variable {p : ℕ} [hp : Fact p.Prime] {a d : ℕ}
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {I : Type*} [Fintype I]

local notation "O" => WittVector p K
local notation "c" => Witt.carry p K

private theorem compare_twice {n m l r : ℕ} {x y : Table O K}
    (ha : Fintype.card K = p^a) (hx : HasWeight p K n l x)
    (hy : HasWeight p K m r y) (he : ExponentsEq K n m) :
    ∃ u v : ℕ, l + (p-1)*u = r + (p-1)*v ∧ c ^ u • x = c ^ v • y := by
  rcases le_total l r with h | h
  · obtain ⟨t,ht,hy'⟩ := HasWeight.compare ha hx hy he h
    exact ⟨t,0,by rw [ht,mul_zero,add_zero],by rw [pow_zero,one_smul,hy']⟩
  obtain ⟨t,ht,hx'⟩ := HasWeight.compare ha hy hx (fun z => (he z).symm) h
  exact ⟨0,t,by rw [ht,mul_zero,add_zero],by rw [pow_zero,one_smul,hx']⟩

/-- The same power of the carry scalar balances the two whole products.
Cancellation uses that the Witt ring is a domain. -/
theorem compare_slots (ha : Fintype.card K = p^a)
    {x y : Fin d → Table O K} {m n l r : Fin d → ℕ}
    (hx : ∀ j, HasWeight p K (n j) (l j) (x j))
    (hy : ∀ j, HasWeight p K (m j) (r j) (y j))
    (he : ∀ j, ExponentsEq K (n j) (m j))
    (hl : ∑ j, l j = ∑ j, r j) : box x = box y := by
  choose u v hlen ht using fun j => compare_twice ha (hx j) (hy j) (he j)
  have huv : ∑ j, u j = ∑ j, v j := by
    have hs := sum_congr (s₁ := univ) rfl (fun j _ => hlen j)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hl] at hs
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt)
      (Nat.add_left_cancel hs)
  have hs := prod_congr (s₁ := univ) rfl (fun j _ => congrArg (push O (slot K j)) (ht j))
  simp only [push_scale,prod_smul,prod_pow_eq_pow_sum,huv] at hs
  exact smul_right_injective _ (pow_ne_zero _ (carry_ne_zero (p := p) (K := K))) hs

omit [CharP K p] [Fintype K] in
theorem regroup_slots (u : I → Fin d) (x : I → Table O K) :
    (∏ i, push O (slot K (u i)) (x i)) =
      box (fun j => ∏ i with u i = j, x i) := by
  rw [← prod_fiberwise univ u,box]
  refine prod_congr rfl fun j _ => ?_
  rw [map_prod]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private theorem slot_weight (w : I → ℕ) (u : I → Fin d) (j : Fin d) :
    HasWeight p K (∑ i, if u i = j then p ^ w i else 0)
      (∑ i with u i = j, 1) (∏ i with u i = j, Witt.theta p K (p ^ w i)) := by
  rw [← sum_filter]
  exact HasWeight.prod (n := fun i => p ^ w i) (d := fun _ => 1)
    (f := fun i => Witt.theta p K (p ^ w i)) (fun _ _ => atom_weight _)

theorem slot_product_eq (ha : Fintype.card K = p^a) (w w' : I → ℕ)
    (u v : I → Fin d) (k : Fin d → ℕ)
    (hu : Witt.Path.Fits K p w k u) (hv : Witt.Path.Fits K p w' k v) :
    (∏ i, push O (slot K (u i)) (Witt.theta p K (p ^ w i))) =
      ∏ i, push O (slot K (v i)) (Witt.theta p K (p ^ w' i)) := by
  rw [regroup_slots,regroup_slots]
  refine compare_slots ha (slot_weight w u) (slot_weight w' v) ?_ ?_
  · intro j
    have convert_fit {r : I → ℕ} {t : I → Fin d} (h : Witt.Path.Fits K p r k t) :
        ExponentsEq K (∑ i, if t i = j then p ^ r i else 0) (k j) := by
      convert! h j using 1
      exact sum_congr rfl fun i _ => by by_cases hi : t i = j <;> simp [hi]
    exact fun z => (convert_fit hu z).trans (convert_fit hv z).symm
  · rw [sum_fiberwise,sum_fiberwise]

end PhasePrices.Polar

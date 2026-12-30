module

public import PriceFiber.Box
public import PriceFiber.Eigen
public import PriceDescent.Uniform

/-! Total length is preserved by placing several products on disjoint axes. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] {m : ℕ}


theorem box_power {u : Fin m → Table R V} {n : Fin m → ℕ}
    (h : ∀ j, u j ∈ aug R V ^ n j) :
    box u ∈ aug R (Fin m → V) ^ (∑ j, n j) := by
  unfold box
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,pow_add]
    exact Ideal.mul_mem_mul (push_power _ (h j)) ih

theorem len_sum {a : ℕ} {C J : Type*} [Fintype C] [Fintype J]
    (Y : J → Paint C a) : len (∑ j, Y j) = ∑ j, len (Y j) := by
  classical
  induction (univ : Finset J) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj,sum_insert hj,len_add,ih]

variable {K : Type*} [Field K] [Fintype K] [Module K V] {p : ℕ} [Fact p.Prime]
variable {a : ℕ} {M : Marks a} {x : Table (WittVector p K) V}
local notation "O" => WittVector p K
local notation "F" => Gen p K (V:=V) (a:=a)

theorem word_power (h : Word F M x) : x ∈ aug O V ^ size M := by
  induction h with
  | nil => simp
  | snoc _ e ih =>
    rw [size_add,size_mark,pow_succ]
    exact Ideal.mul_mem_mul ih (gen_aug e)

theorem colored_power {X : Paint (Fin m) a} {f : Fin m → Table O V}
    (h : Colored F X f) : box f ∈ aug O (Fin m → V) ^ len X := by
  rw [len_eq]
  exact box_power (fun c => word_power (h c))

end PhasePrices.Fiber

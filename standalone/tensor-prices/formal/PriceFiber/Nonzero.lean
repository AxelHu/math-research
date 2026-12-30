module

public import PriceFiber.Weight
public import PriceFiber.Box

/-! Multiplication does not vanish on the selected weight lines. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}

def reg (x : Table O K) := ∀ z ∈ aug O K, x*z = 0 → z = 0

omit [Fintype K] [CharP K p] in
theorem reg_prod {I : Type*} (s : Finset I) (x : I → Table O K) (h : ∀ j, reg (x j)) :
    reg (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reg]
  | insert i s hi ih =>
    intro z hz he
    rw [prod_insert hi,mul_assoc] at he
    exact ih _ hz (h i _ (Ideal.mul_mem_left _ _ hz) he)

theorem reg_basis (N : Marks a) : reg (basis p K N) := by
  intro z hz he
  unfold basis at he
  split at he
  · simpa using he
  · exact Witt.theta_cancel _ hz he

def vec (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (X : Paint (Fin m) a) : Table (WittVector p K) (Fin m → K) :=
  box (fun c => basis p K (X c))

theorem vec_prod_ne (S : Fin n → Paint (Fin m) a) :
    (∏ i, vec p K (S i)) ≠ 0 := by
  intro he
  have ht := congrArg (push O (remain K ∅)) he
  simp only [map_prod,vec,sum_box,map_zero] at ht
  have hu : reg (∏ i, ∏ c, basis p K (S i c)) :=
    reg_prod _ _ fun i => reg_prod _ _ fun c => reg_basis _
  exact Witt.theta_ne_zero p K 1 (hu _ (Witt.theta_mem _ _ _) (by rw [ht, zero_mul]))

omit [CharP K p] in
theorem vec_aug (h : 0 < len B) : vec p K B ∈ aug O (Fin m → K) := by
  obtain ⟨c,i,hc⟩ := peel_paint h
  refine box_aug ⟨c,?_⟩
  have hn : size (B c) ≠ 0 := fun he => by rw [eq_zero_of_size he] at hc; simp at hc
  rw [basis,ite_eq_right hn]
  exact Witt.theta_mem ..

omit [Fintype K] in
theorem tensor_smul_zero {G : Type*} [AddCommGroup G] (c : O) {z : Table O G}
    (hz : z ≠ 0) (he : c • z = 0) : c = 0 := by
  exact (smul_eq_zero.mp he).resolve_right hz

end PhasePrices.Fiber

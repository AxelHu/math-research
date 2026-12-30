module

public import PriceFiber.Void

/-! Joining the old slots preserves both the total index and its degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b


omit [NeZero a] in
theorem one_holds (X : Paint (Fin m) a) (z : Table O G) (h : (D).holds X z)
    (he : len X = 0) : z = 1 := by
  obtain ⟨f,rfl,hf⟩ := h
  have hf1 : f = 1 := by
    funext c
    have hc : Word F (X c) (f c) := hf c
    exact hc.empty (by simp [zero_len he])
  rw [hf1,box_one]

omit [NeZero a] in
theorem letter_power (X : Paint (Fin m) a) (z : Table O G)
    (h : (D).holds X z) : z ∈ aug O G ^ (D).degree X := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [letter_len]
  exact colored_power (X:=X) hf

omit [NeZero a] in
theorem array_power (Y : Fin b → Paint (Fin m) a) (z : Table O (Fin b → G))
    (h : (E).holds Y z) : z ∈ aug O (Fin b → G) ^ (E).degree Y := by
  obtain ⟨f,rfl,hf⟩ := h
  exact box_power (fun j => letter_power _ _ (hf j))

omit [NeZero a] in
theorem fuse (Y : Fin b → Paint (Fin m) a) (z : Table O (Fin b → G))
    (h : (E).holds Y z) :
    polar O b z = 0 ∨ ((∀ j, 0 < len (Y j)) ∧
      (D).holds (∑ j, Y j) (polar O b z)) := by
  obtain ⟨f,rfl,hf⟩ := h
  by_cases he : ∀ j, 0 < len (Y j)
  · refine Or.inr ⟨he,?_⟩
    have ha (j) : f j ∈ aug O G := by
      obtain ⟨u,hu,hw⟩ := hf j
      rw [hu]
      exact colored_aug (X:=Y j) hw (he j)
    rw [polar_box _ ha]
    induction (univ : Finset (Fin b)) using Finset.induction_on with
    | empty => rw [sum_empty,prod_empty]; exact (D).empty
    | insert j s hj ih =>
      rw [sum_insert hj,prod_insert hj]
      exact (D).mul (hf j) ih
  push Not at he
  obtain ⟨j,hj⟩ := he
  exact Or.inl (polar_of_one _ (one_holds _ _ (hf j) (Nat.eq_zero_of_le_zero hj)))

end PhasePrices.Fiber

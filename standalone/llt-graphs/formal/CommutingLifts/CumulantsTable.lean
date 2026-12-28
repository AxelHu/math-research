module
public import CommutingLifts.CumulantsLLT

/-!
# The two Vandermonde shifts and their contingency tables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

/-- The coefficient of x^(a+δ) after multiplying by the alternant
uses precisely the following shifted multiplicities. Writing the
equations additively rules out negative rows, without truncating. -/
def Fits (a : Fin n → ℕ) (σ : Perm (Fin n)) (r : Fin n → ℕ) :=
  ∀ i, r i + i.val = a i + (σ i).val

def sign (σ : Perm (Fin n)) : ℤ := (Perm.sign σ : ℤ)

@[simp] theorem sign_one : sign (1 : Perm (Fin n)) = 1 := by simp [sign]

theorem sign_cases (σ : Perm (Fin n)) : sign σ = 1 ∨ sign σ = -1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with e|e <;> simp [sign,e]

theorem sign_flip (σ : Perm (Fin n)) {i k : Fin n} (h : i ≠ k) :
    sign (σ * swap i k) = -sign σ := by simp [sign,Perm.sign_swap h]

theorem Fits.total {r : Fin n → ℕ} (hr : Fits a σ r) :
    ∑ i, r i = ∑ i, a i := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => hr i
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ Fin.val] at h
  exact Nat.add_right_cancel h

structure Table (a : Fin n → ℕ) (σ τ : Perm (Fin n)) where
  cell : Fin n → Fin n → ℕ
  rows : Fits a σ (fun i => ∑ j, cell i j)
  cols : Fits a τ (fun j => ∑ i, cell i j)

namespace Table
variable (M : Table a σ τ)

@[ext] theorem ext {M N : Table a σ τ} (h : ∀ i j, M.cell i j = N.cell i j) : M = N := by
  cases M
  cases N
  congr
  exact funext fun i => funext (h i)

theorem row (i : Fin n) :
    (∑ j, M.cell i j) + i.val = a i + (σ i).val := M.rows i
theorem col (j : Fin n) :
    (∑ i, M.cell i j) + j.val = a j + (τ j).val := M.cols j

theorem bound (i j : Fin n) : M.cell i j ≤ ∑ b, M.cell i b :=
  single_le_sum (f := M.cell i) (fun _ _ => Nat.zero_le _) (mem_univ _)

instance : Fintype (Table a σ τ) := by
  let code := fun (N : Table a σ τ) (i j : Fin n) =>
    (⟨N.cell i j, by have := N.row i; have := N.bound i j; omega⟩ : Fin (a i + n))
  apply Fintype.ofInjective code
  intro R S he
  exact ext fun i j => congrArg Fin.val (congrFun (congrFun he i) j)

def diagonal (a : Fin n → ℕ) : Table a 1 1 where
  cell i j := if i = j then a i else 0
  rows i := by simp
  cols j := by simp

end Table

abbrev Board (a : Fin n → ℕ) (τ : Perm (Fin n)) :=
  (σ : Perm (Fin n)) × Table a σ τ

theorem board_ext {A B : Board a τ} (h : A.1 = B.1)
    (e : ∀ i j, A.2.cell i j = B.2.cell i j) : A = B := by
  obtain ⟨σ,M⟩ := A
  obtain ⟨ρ,N⟩ := B
  change σ = ρ at h
  subst ρ
  exact congrArg (Sigma.mk σ) (Table.ext e)

end Alternant

end Cumulants

end
end CommutingLifts

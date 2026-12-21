import CutOverlaps.CircleExact
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Polynomial elimination with dimensions of rectangular
spaces of trivariate polynomials. Bounding the three
coordinate degrees separately keeps the later estimates
linear in each of the two input degrees. -/

noncomputable section
open MvPolynomial Module
namespace CutOverlaps.Elimination

abbrev Poly := MvPolynomial (Fin 3) ℂ

def exponents (a b c : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {u | u 0 ≤ a ∧ u 1 ≤ b ∧ u 2 ≤ c}

def box (a b c : ℕ) : Submodule ℂ Poly := restrictSupport ℂ (exponents a b c)

def triple (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a,b,c]

@[simp] theorem triple_zero (a b c : ℕ) : triple a b c 0 = a := by simp [triple]
@[simp] theorem triple_one (a b c : ℕ) : triple a b c 1 = b := by simp [triple]
@[simp] theorem triple_two (a b c : ℕ) : triple a b c 2 = c := by simp [triple]

theorem three (u : Fin 3 →₀ ℕ) : triple (u 0) (u 1) (u 2) = u := by
  ext i
  fin_cases i <;> simp

def enumerate (a b c : ℕ) : ↥(exponents a b c) ≃ Fin (a+1) × Fin (b+1) × Fin (c+1) where
  toFun u := (⟨u.1 0,Nat.lt_succ_of_le u.2.1⟩,⟨u.1 1,Nat.lt_succ_of_le u.2.2.1⟩,
    ⟨u.1 2,Nat.lt_succ_of_le u.2.2.2⟩)
  invFun t := ⟨triple t.1.val t.2.1.val t.2.2.val,by
    simp only [exponents,Set.mem_setOf_eq,triple_zero,triple_one,triple_two]
    exact ⟨Nat.le_of_lt_succ t.1.isLt,Nat.le_of_lt_succ t.2.1.isLt,Nat.le_of_lt_succ t.2.2.isLt⟩⟩
  left_inv _ := Subtype.ext (three _)
  right_inv t := by ext <;> simp

def basis (a b c : ℕ) : Module.Basis (Fin (a+1) × Fin (b+1) × Fin (c+1)) ℂ (box a b c) :=
  (basisRestrictSupport ℂ (exponents a b c)).reindex (enumerate a b c)

instance box_finite (a b c : ℕ) : Module.Finite ℂ (box a b c) :=
  Module.Finite.of_basis (basis a b c)

theorem volume (a b c : ℕ) : finrank ℂ (box a b c) = (a+1)*(b+1)*(c+1) := by
  rw [finrank_eq_card_basis (basis a b c)]
  simp [mul_assoc]

theorem inside {p : Poly} {a b c : ℕ} :
    p ∈ box a b c ↔ degreeOf 0 p ≤ a ∧ degreeOf 1 p ≤ b ∧ degreeOf 2 p ≤ c := by
  rw [box,mem_restrictSupport_iff,degreeOf_le_iff,degreeOf_le_iff,degreeOf_le_iff]
  constructor
  · exact fun h => ⟨fun _ hu => (h hu).1,fun _ hu => (h hu).2.1,fun _ hu => (h hu).2.2⟩
  exact fun ⟨x,y,z⟩ u hu => ⟨x _ hu,y _ hu,z _ hu⟩

end CutOverlaps.Elimination

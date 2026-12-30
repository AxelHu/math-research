module

public import OrderedTranslation.Representation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two elementary unipotent matrix families

The commutator method only needs 2-by-2 matrices. In odd
characteristic alternating two brackets preserves nonvanishing.
-/

namespace OrderedPhases.PolynomialUnits

open Translation Polynomial

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

variable {p : ℕ}

def upper (p : ℕ) : ZMod p →+ Mat p where
  toFun s := !![0,s;0,0]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

def lower (p : ℕ) : ZMod p →+ Mat p where
  toFun s := !![0,0;s,0]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

def diag (s : ZMod p) : Mat p := !![s,0;0,-s]

def symm (s : ZMod p) : Mat p := !![0,s;s,0]

theorem upper_sq (s t : ZMod p) : upper p s * upper p t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two]

theorem lower_sq (s t : ZMod p) : lower p s * lower p t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two]

theorem diag_ne {s : ZMod p} (hs : s ≠ 0) : diag s ≠ 0 :=
  fun h => hs (congrArg (fun a : Mat p => a 0 0) h)

theorem symm_ne {s : ZMod p} (hs : s ≠ 0) : symm s ≠ 0 :=
  fun h => hs (congrArg (fun a : Mat p => a 0 1) h)

def delta (p : ℕ) : Mat p := lower p 1 - upper p 1

theorem first (p : ℕ) :
    upper p 1 * delta p - delta p * upper p 1 = diag 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,diag,delta]

theorem even_step (s : ZMod p) :
    diag s * delta p - delta p * diag s = symm (-2*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,diag,symm,delta] <;> ring

theorem odd_step (s : ZMod p) :
    upper p 1 * symm s - symm s * upper p 1 = diag s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,diag,symm]

noncomputable def rho (p : ℕ) : Ambient (ZMod p) →* (Mat p)[X]ˣ :=
  represent (family (upper p) upper_sq) (family (lower p) lower_sq)

theorem rho_term [NeZero p] : ∀ g, ∃ a, Term 1 (rho p g) a :=
  represent_terms (fun t => ⟨_,family_term _ _ t⟩) (fun t => ⟨_,family_term _ _ t⟩)

theorem rho_A (p : ℕ) : Term 1 (rho p (A 1)) (upper p 1) := by
  rw [rho,represent_A]
  exact family_term _ _ _

theorem rho_u (p : ℕ) : Term 1 (rho p (u 1)) (delta p) := by
  rw [rho,represent_u,delta,sub_eq_add_neg]
  exact (family_term _ _ _).product ((family_term _ _ _).inverse (by omega)) (by omega)

end OrderedPhases.PolynomialUnits

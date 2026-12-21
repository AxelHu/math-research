import PhaseScales.BorderedStability
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Seven cubic readouts with two permutations at each site

The columns for the two copies of each site are kept separate. The
permutations only move a fixed coefficient inside its block, so neither
the table height nor the choice of permutations affects the column bound.
-/

namespace PhaseScales.Seven

open Matrix Finset

/-- The projective points, with the displayed integral representatives. -/
def sites : Fin 7 → ℤ × ℤ :=
  ![(1,0), (0,1), (1,1), (1,2), (2,1), (1,-2), (-2,1)]

/-- The coefficients in the order S³, S²T, ST², T³. -/
def coeff (j : Fin 7) : Fin 4 → ℤ :=
  let s := (sites j).1
  let t := (sites j).2
  ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3]

/-- Coefficients of the diagonal matrix for x₁² + √2 x₂². -/
def phaseCoeff : Fin 4 → OrderTwo := ![0, 1, ⟨0,1⟩, 0]

theorem coeff_row (j : Fin 7) : (∑ r, (coeff j r).natAbs) ≤ 15 := by
  fin_cases j <;> decide

theorem coeff_column (r : Fin 4) :
    weight (phaseCoeff r) + 2 * (∑ j, (coeff j r).natAbs) ≤ 40 := by
  fin_cases r <;> decide

abbrev Vars (I : Type*) := (I ⊕ I) × Fin 4
abbrev Rows (I : Type*) := Fin 7 × (I ⊕ I)

variable {I : Type*} [DecidableEq I]

/-- Each equation compares an input row with an output row. -/
def entry (a b : I) (j : Fin 7) (x : Vars I) : OrderTwo :=
  Sum.elim (fun i => if a = i then ↑(coeff j x.2) else 0)
    (fun i => if b = i then -↑(coeff j x.2) else 0) x.1

def constraints (π τ : Fin 7 → Equiv.Perm I) : Matrix (Rows I) (Vars I) OrderTwo :=
  Matrix.of fun q => Sum.elim (fun i => entry (π q.1 i) i q.1)
    (fun i => entry (τ q.1 i) i q.1) q.2

def signedCoeff (x : Vars I) : OrderTwo :=
  Sum.elim (fun _ => phaseCoeff x.2) (fun _ => -phaseCoeff x.2) x.1

def phase (I : Type*) [DecidableEq I] : Matrix (Vars I) (Vars I) OrderTwo :=
  Matrix.diagonal signedCoeff

theorem phase_symm : (phase I).IsSymm := Matrix.isSymm_diagonal _

theorem constraints_fixed {p : ℕ} {t : ZMod p} (ht : t ^ 2 = 2)
    (π τ : Fin 7 → Equiv.Perm I) :
    spec ht (constraints π τ) = spec (neg_root ht) (constraints π τ) := by
  ext ⟨j,i⟩ ⟨k,r⟩
  cases i <;> cases k <;> simp [spec, constraints, entry, apply_ite] <;> split <;> simp_all

variable [Fintype I]

theorem entry_sum (a b : I) (j : Fin 7) :
    ∑ x, weight (entry a b j x) ≤ 30 := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [entry, apply_ite]
  have := coeff_row j
  omega

theorem entry_permuted (σ : Equiv.Perm I) (j : Fin 7) (x : Vars I) :
    ∑ i, weight (entry (σ i) i j x) = (coeff j x.2).natAbs := by
  rcases x with ⟨i,r⟩
  cases i <;> simp [entry, apply_ite, Equiv.apply_eq_iff_eq_symm_apply]

theorem constraints_column (π τ : Fin 7 → Equiv.Perm I) (x : Vars I) :
    ∑ q, weight (constraints π τ q x) = 2 * (∑ j, (coeff j x.2).natAbs) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (entry_permuted (π j) j x)
    (entry_permuted (τ j) j x)).trans (two_mul _).symm

theorem column_bound (π τ : Fin 7 → Equiv.Perm I) :
    ∀ j, ∑ i, weight (augmented (phase I) (constraints π τ) i j) ≤ 40 := by
  intro j
  rw [Fintype.sum_sum_type]
  cases j with
  | inl x =>
    simp only [augmented, fromBlocks_apply₁₁, fromBlocks_apply₂₁, constraints_column]
    have hx : ∑ i, weight (phase I i x) = weight (phaseCoeff x.2) := by
      rcases x with ⟨i,r⟩
      cases i <;> simp [phase, Matrix.diagonal_apply, signedCoeff, apply_ite]
    rw [hx]
    exact coeff_column _
  | inr q =>
    simp only [augmented, fromBlocks_apply₁₂, transpose_apply, fromBlocks_apply₂₂,
      Matrix.zero_apply, weight_zero, sum_const_zero, add_zero]
    rcases q with ⟨j,i⟩
    cases i with
    | inl i => exact (entry_sum (π j i) i j).trans (by decide)
    | inr i => exact (entry_sum (τ j i) i j).trans (by decide)

omit [DecidableEq I] in
theorem vars_card : 2 * Fintype.card (Vars I) = 16 * Fintype.card I := by
  simp [Vars, Fintype.card_prod]
  omega

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}

/-- Equality of the constrained ranks for every choice of the fourteen
permutations. The exponent uses the number of *variables*, not the number
of rows of the bordered matrix. -/
theorem rank_eq (ht : t ^ 2 = 2) (π τ : Fin 7 → Equiv.Perm I)
    (hp : 40 ^ (32 * Fintype.card I) < p) :
    Module.finrank (ZMod p) (LinearMap.range
      (constrainedForm (spec ht (phase I)) (spec ht (constraints π τ)))) =
    Module.finrank (ZMod p) (LinearMap.range
      (constrainedForm (spec (neg_root ht) (phase I)) (spec ht (constraints π τ)))) := by
  apply constrained_rank_eq ht _ phase_symm _ (constraints_fixed ht π τ)
    (by decide : 0 < 40) (column_bound π τ)
  rw [vars_card, ← pow_mul, show 16 * Fintype.card I * 2 = 32 * Fintype.card I by omega]
  exact hp

end PhaseScales.Seven

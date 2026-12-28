module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Pair observations and graph families with ordered coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

/-- Labels encode an arbitrary set partition by their equality fibres. -/
abbrev Labels (n : ℕ) := Fin n → ℕ

/-- An arbitrary directed attack relation, recorded in reading order. -/
abbrev Attacks (n : ℕ) := Fin n → Fin n → Bool

variable {n : ℕ}

def complete (n : ℕ) : Attacks n := fun _ _ => true

/-- Only the upper triangular entries matter. Loops are always internal. -/
structure Multi (n : ℕ) where
  loops : ℕ
  edge : Fin n → Fin n → ℕ

def internal (c : Labels n) (E : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ c i = c j then E i j else 0

def Multi.score (G : Multi n) (c : Labels n) : ℕ :=
  G.loops + internal c G.edge

def one (n : ℕ) : Labels n := fun _ => 0

def discrete (n : ℕ) : Labels n := fun i => i.val

theorem discrete_score (G : Multi n) : G.score (discrete n) = G.loops := by
  unfold Multi.score internal discrete
  rw [sum_eq_zero,add_zero]
  intro i _
  apply sum_eq_zero
  intro j _
  exact ite_eq_right (fun h => h.1.ne (Fin.ext h.2))

/-- The second letter is the larger of the two. -/
abbrev Binary (n : ℕ) := Fin n → Fin 2

def ones (w : Binary n) : ℕ := ∑ i, (w i).val

def inv (A : Attacks n) (c : Labels n) (w : Binary n) :=
  internal c (fun i j => if A i j = true ∧ w j < w i then 1 else 0)

def slice (A : Attacks n) (c : Labels n) (k : ℕ) : ℤ[X] :=
  ∑ w : Binary n, if ones w = k then X ^ inv A c w else 0

/-- Two-row bialternant readout. The first row has n-k boxes. -/
def profile (A : Attacks n) (k : ℕ) (c : Labels n) : ℤ[X] :=
  slice A c k - if k = 0 then 0 else slice A c (k-1)

variable (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every graph has the same labels for all observations. Repetitions,
arbitrary nonnegative edge multiplicities and positive weights are allowed. -/
def Expansion (F : Labels n → ℤ[X]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ι → Multi n) (a : ι → R),
    (∀ i, 0 < a i) ∧ ∀ c : Labels n,
      (F c).map (Int.castRingHom R) = ∑ i, C (a i) * X ^ (G i).score c

/-- The counting version of the question, with a finite indexed family. -/
def Counting (F : Labels n → ℤ[X]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ι → Multi n),
    ∀ c : Labels n, F c = ∑ i, X ^ (G i).score c

theorem Counting.expand {F : Labels n → ℤ[X]} (h : Counting F) : Expansion R F := by
  obtain ⟨ι,inst,G,hG⟩ := h
  exact ⟨ι,inst,G,fun _ => 1,fun _ => zero_lt_one,fun c => by
    simp [hG c,Polynomial.map_sum]⟩

end CommonGraphs

end
end CommutingLifts

module
public import CommutingLifts.MarkedLayersFourier
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.CharP.Algebra

/-!
# A right inverse for the cyclic restriction table in characteristic p
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

open Matrix

namespace Cyclic

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The p-regular part suffices to compute the trace in the ground field. -/
theorem regular_trace [Nonempty D] (a b : Matrix D D K) (comm : Commute a b)
    (n : ℕ) (h : a ^ p ^ n = b ^ p ^ n) : trace a = trace b := by
  let : CharP (Matrix D D K) p :=
    charP_of_injective_algebraMap (algebraMap K (Matrix D D K)).injective p
  have hnil : IsNilpotent (a-b) :=
    ⟨p^n, by rw [sub_pow_char_pow_of_commute p n comm, h, sub_self]⟩
  exact sub_eq_zero.mp ((trace_sub _ _).symm.trans (isNilpotent_trace_of_isNilpotent hnil).eq_zero)

variable {S G L : Type*} [DecidableEq S] [Fintype G] [Fintype L]
variable {I : S → Type*} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
variable (ρ : ∀ s, G → Matrix (I s) (I s) K)

/-- Column t of W is an element of the group algebra mapping to a
single diagonal matrix unit in simple factor t and to zero elsewhere. -/
theorem matrix_units (W : Matrix G S K) (row : ∀ s, I s)
    (hw : ∀ s t, (∑ g, W g t • ρ s g) =
      if s = t then Matrix.single (row s) (row s) 1 else 0) :
    (Matrix.of fun s g => trace (ρ s g)) * W = 1 := by
  ext s t
  have h := congrArg trace (hw s t)
  rw [trace_sum] at h
  simp only [trace_smul, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, mul_comm _ (W _ _)]
  rw [h]
  split <;> simp

variable [∀ s, Nonempty (I s)]

/-- C is the restriction multiplicity table and E evaluates the cyclic
characters on the regular part. Thus the columns of C, i.e. the
projective classes induced from cyclic subgroups, span over K. -/
theorem split (W : Matrix G S K) (row : ∀ s, I s)
    (hw : ∀ s t, (∑ g, W g t • ρ s g) =
      if s = t then Matrix.single (row s) (row s) 1 else 0)
    (C : Matrix S L K) (E : Matrix L G K) (reg : G → G)
    (hcomm : ∀ s g, Commute (ρ s (reg g)) (ρ s g))
    (hpow : ∀ s g, ∃ n : ℕ, ρ s (reg g) ^ p ^ n = ρ s g ^ p ^ n)
    (hres : ∀ s g, (C * E) s g = trace (ρ s (reg g))) :
    C * (E * W) = 1 := by
  have table : C * E = Matrix.of fun s g => trace (ρ s g) := by
    ext s g
    obtain ⟨n, hn⟩ := hpow s g
    rw [hres, Matrix.of_apply]
    exact regular_trace p _ _ (hcomm s g) n hn
  rw [← Matrix.mul_assoc, table, matrix_units ρ W row hw]

end Cyclic

end MarkedLayers

end
end CommutingLifts

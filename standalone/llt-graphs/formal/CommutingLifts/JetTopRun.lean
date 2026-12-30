module
public import CommutingLifts.JetTopDeterminant
public import CommutingLifts.JetTopRankOne

/-!
# Reduction of the block boundary tests to alternating matching coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv Matrix
variable {ι K : Type*} [Fintype ι] [CommRing K]

/-- The affected row is present. The column at the boundary is unused, so its
entries at earlier rows are free parameters. -/
def linked (M : ι → ι → K) (u : ι → K) (b : ι) :=
  fun i j => M i j - u i * M b j

def Tests (x y : ι → ℕ) (c : Perm ι → K) :=
  ∀ M, Valid x y M →
    (∀ a b, a ≠ b → x a = x b → eval c (shear M a b) = eval c M) ∧
    (∀ b u, (∀ i, u i ≠ 0 → x i < x b) → eval c (linked M u b) = eval c M)

lemma fixed_of_tests {x y : ι → ℕ} {c : Perm ι → K} (ht : Tests x y c) :
    Fixed x y c := by
  intro M valid a b hab le
  rcases le.eq_or_lt with eq | lt
  · exact (ht M valid).1 a b hab eq
  let u := fun i => if i = a then (-1:K) else 0
  have early : ∀ i, u i ≠ 0 → x i < x b := by
    intro i hi
    by_cases e : i = a
    · rw [e]
      exact lt
    · exact False.elim (hi (by simp [u, e]))
  have e : shear M a b = linked M u b := by
    funext i j
    by_cases e : i = a <;> simp [linked, shear, u, e]
  rw [e]
  exact (ht M valid).2 _ _ early

lemma minor_join (M : ι → ι → K) (u : ι → K) (b : ι) (hu : u b = 0) :
    minor (linked M u b) = minor M := by
  let P := Matrix.of M
  have e : Matrix.of (linked M u b) =
      P - replicateCol Unit u * replicateRow Unit (P b) := by
    ext i j
    simp [P, linked, Matrix.mul_apply]
  change (Matrix.of (linked M u b))ᵀ.det = Pᵀ.det
  rw [Matrix.det_transpose, Matrix.det_transpose, e]
  exact rank_one_preserve _ _ _ hu

lemma parity_tests (x y : ι → ℕ) : Tests x y (parity K) := by
  intro M valid
  constructor
  · exact fun a b ne he => parity_fixed x y M valid a b ne he.le
  · intro b u earlier
    rw [parity_eval, parity_eval, minor_join]
    exact of_not_not (fun ne => (lt_irrefl _ (earlier b ne)))

/-- Restriction to the open matrix chart is zero when the walk fails.
Otherwise it is a scalar multiple of the determinant, and the determinant
itself passes all these tests. -/
theorem classify [Nontrivial K] (x y : ι → ℕ) :
    (∀ c : Perm ι → K, Tests x y c → ∃ z, ∀ M : ι → ι → K,
      Valid x y M → eval c M = z * minor M) ∧
    (Prefix x y ↔ ∃ c : Perm ι → K, Tests x y c ∧
      ∃ M : ι → ι → K, Valid x y M ∧ eval c M ≠ 0) := by
  refine ⟨fun _ ht => rigidity (fixed_of_tests ht), ?_⟩
  constructor
  · intro h
    exact ⟨_, parity_tests _ _, parity_nonzero h⟩
  · rintro ⟨c, ht, M, valid, ne⟩
    exact (prefix_classification (K := K) x y).mpr ⟨c, fixed_of_tests ht, M, valid, ne⟩
end Match

end JetTop

end
end CommutingLifts

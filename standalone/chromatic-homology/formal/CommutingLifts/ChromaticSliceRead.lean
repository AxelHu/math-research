module
public import CommutingLifts.ChromaticSlicePairs

/-!
# Linear tests of the cokernel and their extension to unordered pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {G : Graph V}

/-- Linear tests, without any relation yet imposed. -/
abbrev Test (G : Graph V) (N r : ℕ) (P : Type*) [AddCommGroup P] :=
  (Target G N r →₀ ℤ) →ₗ[ℤ] P

/-- A test descends precisely if it kills the integral first differential. -/
def Descends (f : Test G N r P) : Prop := ∀ c, f (first G N r c) = 0

def readPair (f : Test G N r P) (i j : V) (a : V → ℕ) :=
  f (edgeVector G N r i j a)

theorem read_flip (f : Test G N r P) (i j : V) (a : V → ℕ) :
    readPair f i j a = readPair f j i a :=
  congrArg f (edgeVector_flip G N r i j a)

theorem read_erase (f : Test G N r P) (i j : V) (a : V → ℕ) (s t : ℕ) :
    readPair f i j (a + dot i s + dot j t) = readPair f i j a :=
  congrArg f (edgeVector_erase G N r i j a s t)

theorem read_absent (f : Test G N r P) {i j : V}
    (hne : ¬ G (min i j) (max i j)) (a : V → ℕ) : readPair f i j a = 0 := by
  simp [readPair, edgeVector, hne]

theorem read_generator (f : Test G N r P) (e : Target G N r) :
    readPair f e.i e.j e.b = f (Finsupp.single e 1) := by
  rw [readPair, edgeVector_target]

theorem test_zero {f : Test G N r P} (h : ∀ e : Target G N r, readPair f e.i e.j e.b = 0) :
    f = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  change f x = 0
  refine Finsupp.induction_linear x (map_zero f) ?_ ?_
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]
  · intro e z
    have he := h e
    rw [read_generator] at he
    have h' := congrArg (z • ·) he
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero] at h'
    exact h'

theorem test_column (f : Test G N r P) (a : Source V N r) :
    f (first G N r (Finsupp.single a 1)) = row N (readPair f) a.val := by
  rw [first_single]
  simp only [row, map_sum, apply_ite (⇑f), map_zero, readPair]

theorem descends_iff (f : Test G N r P) : Descends f ↔ Relations N r (readPair f) := by
  constructor
  · intro h
    refine ⟨read_flip f, read_erase f, ?_⟩
    intro a hp hw
    have hc := test_column f (⟨a, hp, hw⟩ : Source V N r)
    exact hc.symm.trans (h _)
  · intro hu c
    refine Finsupp.induction_linear c (by simp) ?_ ?_
    · intro a b ha hb
      rw [map_add, map_add, ha, hb, add_zero]
    · intro a z
      have he := (test_column f a).trans (hu.eqn a.val a.property.1 a.property.2)
      have h' := congrArg (z • ·) he
      rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero] at h'
      exact h'

theorem Descends.not_surjective {f : Test G N r P} (hf : Descends f) (h : f ≠ 0) :
    ¬ Function.Surjective (first G N r) := by
  intro sur
  apply h
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := sur x
  exact hf c

theorem descends_mkQ (G : Graph V) (N r : ℕ) :
    Descends (G := G) (N := N) (r := r) (first G N r).range.mkQ := by
  intro c
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨c, rfl⟩

end ChromaticSlice

end
end CommutingLifts

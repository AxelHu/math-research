module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Exactness and independent lifts for a filtration by open sets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Function Module

/-!
Fix a weight and take the direct sum over all cohomological degrees.
The connecting morphism preserves this weight. At step n we add S n to
U n. The test takes values in Z n, which can have larger dimension than
the source of the lift F n. Only the two spaces F n and S n need the
same finite dimension. The limit V can be infinite dimensional.
-/

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {U S F Z : ℕ → Type*}
    [∀ n, AddCommGroup (U n)] [∀ n, Module K (U n)]
    [∀ n, AddCommGroup (S n)] [∀ n, Module K (S n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)]
    [∀ n, AddCommGroup (Z n)] [∀ n, Module K (Z n)]

/-- An element dying at some finite stage of a sequential system. -/
inductive Dies (step : ∀ n, U n →ₗ[K] U (n+1)) : ∀ n, U n → Prop where
  | now (n) : Dies step n 0
  | later {n} {x : U n} : Dies step (n+1) (step n x) → Dies step n x

/-- The exact triangles and the two independent tests on a stratum.
The test of a lift need not coincide with the Euler map on the stratum. -/
structure Layers (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (U S F Z : ℕ → Type*)
    [∀ n, AddCommGroup (U n)] [∀ n, Module K (U n)]
    [∀ n, AddCommGroup (S n)] [∀ n, Module K (S n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module K (F n)]
    [∀ n, AddCommGroup (Z n)] [∀ n, Module K (Z n)] where
  step : ∀ n, U n →ₗ[K] U (n+1)
  restrict : ∀ n, U (n+1) →ₗ[K] S n
  boundary : ∀ n, S n →ₗ[K] U n
  exactU : ∀ n, Exact (step n) (restrict n)
  exactS : ∀ n, Exact (restrict n) (boundary n)
  exactNext : ∀ n, Exact (boundary n) (step n)
  into : ∀ n, U n →ₗ[K] V
  comm : ∀ n x, into (n+1) (step n x) = into n x
  cover : ∀ v, ∃ n, v ∈ LinearMap.range (into n)
  detectsDeath : ∀ n x, into n x = 0 → Dies step n x
  test : ∀ n, V →ₗ[K] Z n
  euler : ∀ n, S n →ₗ[K] Z n
  eulerInj : ∀ n, Injective (euler n)
  atStep : ∀ n x, test n (into (n+1) x) = euler n (restrict n x)
  lift : ∀ n, F n →ₗ[K] V
  diagonal : ∀ n, Injective ((test n).comp (lift n))
  cross : ∀ i j, i ≠ j → ∀ x, test i (lift j x) = 0
  sameRank : ∀ n, finrank K (F n) = finrank K (S n)

namespace Layers

variable (L : Layers K V U S F Z)

theorem lower {n : ℕ} {v : V} (hv : v ∈ LinearMap.range (L.into (n+1)))
    (hz : L.test n v = 0) : v ∈ LinearMap.range (L.into n) := by
  obtain ⟨x, rfl⟩ := hv
  rw [L.atStep] at hz
  have hr : L.restrict n x = 0 := L.eulerInj n (hz.trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := (L.exactU n x).mp hr
  exact ⟨y, (L.comm n y).symm⟩

theorem range_mono {i j : ℕ} (h : i ≤ j) :
    LinearMap.range (L.into i) ≤ LinearMap.range (L.into j) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    intro v hv
    obtain ⟨x, rfl⟩ := ih hv
    exact ⟨L.step n x, L.comm n x⟩

/-- A class with no tests after stage i can be represented there.
This uses neither injectivity into the limit nor a bound on its size. -/
theorem early (i : ℕ) {v : V} (hz : ∀ j, i ≤ j → L.test j v = 0) :
    v ∈ LinearMap.range (L.into i) := by
  obtain ⟨n, hn⟩ := L.cover v
  by_cases h : n ≤ i
  · exact L.range_mono h hn
  have h' : i ≤ n := Nat.le_of_not_ge h
  clear h
  induction n, h' using Nat.le_induction with
  | base => exact hn
  | succ n hin ih =>
    exact ih (L.lower hn (hz n hin))

theorem lift_early (n : ℕ) (x : F n) :
    L.lift n x ∈ LinearMap.range (L.into (n+1)) :=
  L.early (n+1) fun j hj => L.cross j n (by omega) x

variable [∀ n, FiniteDimensional K (S n)]

theorem test_range (n : ℕ) :
    LinearMap.range ((L.test n).comp (L.lift n)) = LinearMap.range (L.euler n) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := L.lift_early n x
    exact ⟨L.restrict n y, by rw [← L.atStep, hy]; rfl⟩
  rw [LinearMap.finrank_range_of_inj (L.diagonal n),
    LinearMap.finrank_range_of_inj (L.eulerInj n), L.sameRank]

theorem onto (n : ℕ) : Surjective (L.restrict n) := by
  intro y
  have h := LinearMap.mem_range_self (L.euler n) y
  rw [← L.test_range] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨v, hv⟩ := L.lift_early n x
  exact ⟨v, L.eulerInj n (by rw [← L.atStep, hv]; exact hx)⟩

theorem no_boundary (n : ℕ) (x : S n) : L.boundary n x = 0 :=
  (L.exactS n x).mpr (L.onto n x)

theorem step_injective (n : ℕ) : Injective (L.step n) := by
  intro x y h
  obtain ⟨z, hz⟩ := (L.exactNext n (x-y)).mp (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp (hz.symm.trans (L.no_boundary n z))

theorem into_injective (n : ℕ) : Injective (L.into n) := by
  have alive : ∀ i (z : U i), Dies L.step i z → z = 0 := by
    intro i z hz
    induction hz with
    | now => rfl
    | @later i x _ ih => exact L.step_injective i (ih.trans (map_zero _).symm)
  intro x y h
  exact sub_eq_zero.mp (alive n (x-y) (L.detectsDeath n _ (by rw [map_sub, h, sub_self])))



end Layers

end Shift

end
end CommutingLifts

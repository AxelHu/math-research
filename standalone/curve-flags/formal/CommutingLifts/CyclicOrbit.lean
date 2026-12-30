module
public import CommutingLifts.CyclicUnit

/-!
# Preserving the colors in marked centralizer orbits
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cyclic

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- Projection to the degree-zero part of an endomorphism. -/
def diagonalPart (P : ι → End K V) (f : End K V) : End K V :=
  ∑ i, P i * f * P i

variable {P : ι → End K V}

lemma diagonal_apply (f : End K V) (x : V) :
    diagonalPart P f x = ∑ i, P i (f (P i x)) := by
  simp only [diagonalPart, LinearMap.sum_apply, mul_apply_eq_comp]

lemma diagonal_transport {T f : End K V} {p : Equiv.Perm ι}
    (ht : ∀ i x, T (P i x) = P (p i) (T x)) (hf : ∀ x, T (f x) = f (T x))
    (x : V) : T (diagonalPart P f x) = diagonalPart P f (T x) := by
  rw [diagonal_apply, diagonal_apply, map_sum]
  simp_rw [ht, hf, ht]
  exact Equiv.sum_comp p (fun i => P i (f (P i (T x))))

variable (orth : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0)
    (proj : ∀ i x, P i (P i x) = P i x)

include orth proj in
lemma diagonal_projection (j : ι) (f : End K V) (x : V) :
    P j (diagonalPart P f x) = diagonalPart P f (P j x) := by
  rw [diagonal_apply, diagonal_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst i
    rw [proj, proj]
  · rw [orth j i (Ne.symm h), orth i j h, map_zero, map_zero]

include orth in
lemma diagonal_pure {c : ι} {f : End K V} {u v : V}
    (hu : P c u = u) (hv : P c v = v) (hf : f u = v) :
    diagonalPart P f u = v := by
  rw [diagonal_apply, Finset.sum_eq_single c]
  · rw [hu, hf, hv]
  · intro i _ hi
    have h : P i u = 0 := by
      calc
        P i u = P i (P c u) := by rw [hu]
        _ = 0 := orth i c hi u
    rw [h, map_zero, map_zero]
  · simp

include orth proj in
/-- Conjugacy of two pure vectors under the full centralizer implies
conjugacy under its degree-zero subgroup. The color shift need only be
a permutation and the operator need not be nilpotent. -/
theorem pure_conjugacy [Infinite K] [FiniteDimensional K V]
    {p : Equiv.Perm ι} {T : End K V} (ht : ∀ i x, T (P i x) = P (p i) (T x))
    {c : ι} {u v : V} (hu : P c u = u) (hv : P c v = v)
    (f : V ≃ₗ[K] V) (htf : ∀ x, T (f x) = f (T x)) (hf : f u = v) :
    ∃ g : V ≃ₗ[K] V, g u = v ∧ (∀ x, T (g x) = g (T x)) ∧
      ∀ i x, P i (g x) = g (P i x) := by
  have ht' : ∀ x, T (f.symm x) = f.symm (T x) := by
    intro x
    apply f.injective
    rw [← htf, f.apply_symm_apply, f.apply_symm_apply]
  have h1 := diagonal_pure orth (f := f.toLinearMap) hu hv hf
  have h2 := diagonal_pure orth (f := f.symm.toLinearMap) hv hu (f.symm_apply_eq.mpr hf.symm)
  obtain ⟨g, hg, h⟩ := simultaneous_unit h1 h2
  exact ⟨g, hg, h T (diagonal_transport ht htf) (diagonal_transport ht ht'),
    fun i => h _ (diagonal_projection orth proj i _) (diagonal_projection orth proj i _)⟩

end Cyclic

end
end CommutingLifts

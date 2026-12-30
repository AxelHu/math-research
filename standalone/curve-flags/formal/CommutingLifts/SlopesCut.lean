module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Lifting the full equation on a cut with zero invariant core
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Slopes

open Module

variable {K B D U V : Type*} [Field K]
  [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

lemma extend_factor (f : U →ₗ[K] V) (g : U →ₗ[K] D) (h : f.ker ≤ g.ker) :
    ∃ H : V →ₗ[K] D, ∀ x, H (f x) = g x := by
  let lift := (f.ker.liftQ g h).comp (f.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨H, hh⟩ := LinearMap.exists_extend lift
  refine ⟨H, fun x => ?_⟩
  have hx : f x ∈ f.range := LinearMap.mem_range_self f x
  have eq := LinearMap.congr_fun hh (⟨f x, hx⟩ : f.range)
  change H (f x) = f.ker.liftQ g h (f.quotKerEquivRange.symm ⟨f x, hx⟩) at eq
  rwa [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at eq


/-- A correction vanishing on C can solve the residual equation on J(C)
exactly when the first smaller cut has already been treated. -/
theorem cut_extend (J : End K B) (A : End K D) (C : Submodule K B)
    (F X : B →ₗ[K] D) (hx : ∀ b ∈ C ⊓ C.comap J, A (X b) - X (J b) = F b) :
    ∃ Y : B →ₗ[K] D, (∀ b ∈ C, Y b = X b) ∧ ∀ b ∈ C, A (Y b) - Y (J b) = F b := by
  let f : C →ₗ[K] B ⧸ C := C.mkQ.comp (J.comp C.subtype)
  let g : C →ₗ[K] D := ((A.comp X - X.comp J) - F).comp C.subtype
  have h : f.ker ≤ g.ker := by
    intro c hc
    change C.mkQ (J c.val) = 0 at hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    change A (X c.val) - X (J c.val) - F c.val = 0
    exact sub_eq_zero.mpr (hx c.val ⟨c.property, hc⟩)
  obtain ⟨H, hH⟩ := extend_factor f g h
  have same (b : B) (hb : b ∈ C) : (X + H.comp C.mkQ) b = X b := by
    have z : C.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hb
    rw [LinearMap.add_apply, LinearMap.comp_apply, z, map_zero, add_zero]
  refine ⟨X + H.comp C.mkQ, same, fun b hb => ?_⟩
  have eq := hH ⟨b, hb⟩
  change H (C.mkQ (J b)) = A (X b) - X (J b) - F b at eq
  rw [same b hb, LinearMap.add_apply, LinearMap.comp_apply, eq]
  abel


/-- A cut is primitive if it contains no nonzero invariant subspace. -/
def PrimitiveCut (J : End K B) (C : Submodule K B) : Prop :=
  ∀ P : Submodule K B, P ≤ C → (∀ b ∈ P, J b ∈ P) → P = ⊥

/-- On a primitive cut the entire Sylvester equation may be prescribed.
In particular this works when the two endomorphisms have common spectrum. -/
theorem cut_solve [FiniteDimensional K B] (J : End K B) (A : End K D)
    (C : Submodule K B) (hc : PrimitiveCut J C) (F : B →ₗ[K] D) :
    ∃ X : B →ₗ[K] D, ∀ b ∈ C, A (X b) - X (J b) = F b := by
  by_cases hz : C = ⊥
  · subst C
    exact ⟨0, by simp⟩
  let C' := C ⊓ C.comap J
  have lt : C' < C := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    apply hz
    apply hc _ le_rfl
    intro b hb
    have hb' : b ∈ C' := he.symm ▸ hb
    exact hb'.2
  have hp : PrimitiveCut J C' := fun P hP => hc P (hP.trans lt.le)
  obtain ⟨X, hx⟩ := cut_solve J A C' hp F
  obtain ⟨Y, _, hy⟩ := cut_extend J A C F X hx
  exact ⟨Y, hy⟩
termination_by finrank K C
decreasing_by exact Submodule.finrank_lt_finrank_of_lt lt


/-- A degree-zero correction works when all three given maps shift the
colors by the same permutation. The cut must be closed under projections. -/
theorem graded_solution [FiniteDimensional K B] {ι : Type*} [Fintype ι]
    (J : End K B) (A : End K D) (C : Submodule K B) (hc : PrimitiveCut J C)
    (F : B →ₗ[K] D) (P : ι → End K B) (Q : ι → End K D) (p : Equiv.Perm ι)
    (cut : ∀ i b, b ∈ C → P i b ∈ C)
    (hJ : ∀ i b, J (P i b) = P (p i) (J b)) (hA : ∀ i d, A (Q i d) = Q (p i) (A d))
    (hF : ∀ i b, F (P i b) = Q (p i) (F b))
    (idem : ∀ i b, P i (P i b) = P i b) (dec : ∀ b, ∑ i, P i b = b) :
    ∃ X : B →ₗ[K] D, ∀ b ∈ C,
      A (∑ i, Q i (X (P i b))) - ∑ i, Q i (X (P i (J b))) = F b := by
  obtain ⟨X, hx⟩ := cut_solve J A C hc F
  refine ⟨X, fun b hb => ?_⟩
  rw [map_sum, ← Equiv.sum_comp p (fun i => Q i (X (P i (J b)))), ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, F (P i b) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hA, ← hJ, ← map_sub, hx _ (cut i b hb)]
      rw [← hF, idem]
    _ = F b := by rw [← map_sum, dec]

end Slopes

end
end CommutingLifts

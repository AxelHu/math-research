module
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Common transverse planes and ranks of constrained jet maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Module

namespace Marked

variable {K : Type*} [Field K] {V W Z : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

/-- Independent equations on a jet space cost their full rank when
every infinitesimal kernel vector is invisible to the equations. -/
theorem constrained [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (jets : V →ₗ[K] Z) (surj : Function.Surjective jets)
    (invisible : LinearMap.ker f ≤ LinearMap.ker jets) :
    finrank K (W ⧸ (LinearMap.ker jets).map f) =
      finrank K (W ⧸ LinearMap.range f) + finrank K Z := by
  have hf := f.finrank_range_add_finrank_ker
  have hj := jets.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top] at hj
  have h := (f.domRestrict (LinearMap.ker jets)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← (LinearMap.ker jets).finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.mpr invisible] at h
  have h₁ := (LinearMap.range f).finrank_quotient_add_finrank
  have h₂ := ((LinearMap.ker jets).map f).finrank_quotient_add_finrank
  omega

/-- Finitely many extra directions give one transverse plane for an
arbitrary collection of images. Neither the images nor their parameter
set need be finite. -/
theorem transverse [Infinite K] [FiniteDimensional K V] {ι : Type*} [Finite ι] [Nonempty ι]
    (base : Submodule K V) (v : ι → V) (outside : ∀ i, v i ∉ base) :
    ∃ T : Submodule K V, finrank K T + 1 ≤ finrank K (V ⧸ base) ∧
      ∀ M : Submodule K V, base ≤ M → (∃ i, v i ∈ M) → T ⊔ M = ⊤ := by
  let q := base.mkQ
  have nq (i : ι) : q (v i) ≠ 0 :=
    mt (Submodule.Quotient.mk_eq_zero base).mp (outside i)
  obtain ⟨l, hl⟩ := exists_dual_forall_apply_ne_zero (K := K) (fun i => q (v i)) nq
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr base.mkQ_surjective)
  have section_eq (x : V ⧸ base) : q (s x) = x := LinearMap.congr_fun hs x
  refine ⟨l.ker.map s, ?_, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have surj : Function.Surjective l := by
      intro c
      refine ⟨(c / l (q (v i))) • q (v i), ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hl i)]
    have h := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_self] at h
    have le := Submodule.finrank_map_le s l.ker
    omega
  · rintro M hM ⟨i, hi⟩
    apply Submodule.eq_top_iff'.mpr
    intro x
    let a := l (q x) / l (q (v i))
    let y := q x - a • q (v i)
    have hy : y ∈ l.ker := by
      rw [LinearMap.mem_ker]
      unfold y a
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hl i), sub_self]
    have hb : x - s y - a • v i ∈ base := by
      apply (Submodule.Quotient.mk_eq_zero base).mp
      change q (x - s y - a • v i) = 0
      rw [map_sub, map_sub, map_smul, section_eq]
      unfold y
      rw [sub_sub_cancel, sub_self]
    have hm : x - s y ∈ M := by
      simpa only [sub_add_cancel] using M.add_mem (hM hb) (M.smul_mem a hi)
    exact Submodule.mem_sup.mpr
      ⟨s y, ⟨y, hy, rfl⟩, x - s y, hm, add_sub_cancel _ _⟩

end Marked

end Shift

end
end CommutingLifts

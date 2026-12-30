module

public import FourDimension.Eigen

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


variable {E ι Y : Type*} [AddCommGroup E] [Module ℂ E]

/-- The operators need not commute on the ambient space, or preserve S.
Only their values on the displayed eigenvectors enter the argument. -/
lemma separated_bound [Fintype ι] (T : Y → E →ₗ[ℂ] E) (ev : ι → Y → ℂ)
    (v : ι → E) (hn : ∀ i, v i ≠ 0)
    (he : ∀ i y, T y (v i) = ev i y • v i)
    (hd : Function.Injective ev)
    {S : Submodule ℂ E} [FiniteDimensional ℂ S] (hs : ∀ i, v i ∈ S) :
    Fintype.card ι ≤ Module.finrank ℂ S := by
  classical
  have separate (i : ι) (L : Finset ι) (hi : i ∉ L) (a : ℂ) (g : ι → ℂ)
      (h : a • v i + ∑ j ∈ L, g j • v j = 0) : a = 0 := by
    induction L using Finset.induction_on generalizing a g with
    | empty =>
      simp only [Finset.sum_empty, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right (hn _)
    | @insert j L hj ih =>
      simp only [Finset.mem_insert, not_or] at hi
      obtain ⟨y, hy⟩ := Function.ne_iff.mp (hd.ne hi.1)
      let R := T y - ev j y • (LinearMap.id : E →ₗ[ℂ] E)
      have hr (k : ι) : R (v k) = (ev k y - ev j y) • v k := by
        simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, he, sub_smul]
      have h' := congrArg R h
      rw [Finset.sum_insert hj] at h'
      simp only [map_zero, map_add, map_smul, map_sum, hr, sub_self, zero_smul, smul_zero,
        zero_add, smul_smul] at h'
      exact (mul_eq_zero.mp (ih hi.2 _ (fun k => g k * (ev k y - ev j y)) h')).resolve_right
        (sub_ne_zero.mpr hy)
  have independent : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    apply separate i (Finset.univ.erase i) (Finset.notMem_erase _ _) _ g
    rw [Finset.add_sum_erase _ (fun j => g j • v j) (Finset.mem_univ i), h]
  let w (i : ι) : S := ⟨v i, hs i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp S.subtype independent
  exact hw.fintype_card_le_finrank

end FourDimension

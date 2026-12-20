import TangentChains.MinimalCover

/-! Positive Gaussian elimination for the private points of a minimal
cover. At each step the covering property protects every diagonal. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {F : ι → E →ₗ[ℝ] ℝ}

structure PositiveOperations (C : Set E) : Prop where
  move : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, 0 ≤ t → x + t • y ∈ C
  scale : ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C

theorem private_pos (hc : ∀ x ∈ C, ∃ i, 0 < F i x) {i : ι} {x : E}
    (hx : x ∈ C) (hn : ∀ j, j ≠ i → F j x ≤ 0) : 0 < F i x := by
  obtain ⟨j,hj⟩ := hc _ hx
  by_cases hj' : j = i
  · rwa [← hj']
  exact (hj.not_ge (hn j hj')).elim

theorem eliminate_rows (hm : PositiveOperations C) (hc : ∀ x ∈ C, ∃ i, 0 < F i x)
    (hw : ∀ i, ∃ x ∈ C, ∀ j, j ≠ i → F j x ≤ 0) (J : Finset ι) :
    ∀ i, ∃ x ∈ C, (∀ j, j ≠ i → F j x ≤ 0) ∧ (∀ j ∈ J, j ≠ i → F j x = 0) := by
  induction J using Finset.induction_on with
  | empty =>
    intro i
    obtain ⟨x,hx,hn⟩ := hw i
    exact ⟨x,hx,hn,by simp⟩
  | @insert q J hq ih =>
    intro i
    obtain ⟨x,hx,hn,he⟩ := ih i
    by_cases hi : i = q
    · subst q
      refine ⟨x,hx,hn,?_⟩
      intro j hj hj'
      exact he _ ((Finset.mem_insert.mp hj).resolve_left hj') hj'
    obtain ⟨y,hy,hy',hz⟩ := ih q
    have hp := private_pos hc hy hy'
    let t := -F q x / F q y
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (hn q (Ne.symm hi))) hp.le
    have hu : F q (x + t • y) = 0 := by
      rw [map_add,map_smul,smul_eq_mul]
      unfold t
      rw [div_mul_cancel₀ _ hp.ne',add_neg_cancel]
    refine ⟨_,hm.move hx hy ht,?_,?_⟩
    · intro j hj
      by_cases heq : j = q
      · subst j
        exact hu.le
      rw [map_add,map_smul,smul_eq_mul]
      exact add_nonpos (hn _ hj) (mul_nonpos_of_nonneg_of_nonpos ht (hy' _ heq))
    intro j hj hj'
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hu
    have hjq : j ≠ q := fun h => hq (h ▸ hj)
    rw [map_add,map_smul,he j hj hj',hz j hj hjq,smul_zero,add_zero]

theorem positive_pivots [Fintype ι] (hm : PositiveOperations C)
    (hc : ∀ x ∈ C, ∃ i, 0 < F i x)
    (hw : ∀ i, ∃ x ∈ C, ∀ j, j ≠ i → F j x ≤ 0) :
    ∃ z : ι → E, (∀ i, z i ∈ C) ∧ ∀ i j, F j (z i) = if i = j then 1 else 0 := by
  choose x hx hn he using eliminate_rows hm hc hw Finset.univ
  have hp (i) := private_pos hc (hx i) (hn i)
  refine ⟨fun i => (F i (x i))⁻¹ • x i,fun i => hm.scale (hx i) (inv_pos.mpr (hp i)),?_⟩
  intro i j
  rw [map_smul,smul_eq_mul]
  split
  next h => subst j; exact inv_mul_cancel₀ (hp i).ne'
  next h => rw [he i j (Finset.mem_univ j) (Ne.symm h),mul_zero]

end TangentChains.Reduction

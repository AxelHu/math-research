import ChainOptima.UniformReduction

/-! For a fixed finite list of nonnegative objectives, choose a common
replacement before specifying any scalarization. Only the indices of
the positive objectives matter when all large points have been avoided. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} [Fintype ι] {P : Set (Finset α)}
    {R U : Finset α} {W : ι → α → ℝ} {L : ℝ}

def live (W : ι → α → ℝ) (T : Finset α) : Finset ι :=
  Finset.univ.filter fun i => 0 < ∑ x ∈ T, W i x

theorem live_bound (hW : ∀ i, Controlled P (W i)) (hL : 0 < L)
    (U : Finset α) (i : ι) :
    ∃ F : Finset α, ∀ T ∈ P, Disjoint T F →
      L * (∑ x ∈ T, W i x) ≤ ∑ x ∈ U, W i x ∨ i ∉ live W U := by
  by_cases h : i ∈ live W U
  · have hp := (Finset.mem_filter.mp h).2
    obtain ⟨F,hF⟩ := (hW i).tail _ (div_pos hp hL)
    refine ⟨F,?_⟩
    intro T ht hd
    exact Or.inl ((le_div_iff₀' hL).mp ((Finset.sum_le_sum
      fun x (_ : x ∈ T) => le_abs_self (W i x)).trans (hF T ht hd)))
  exact ⟨∅,fun _ _ _ => Or.inr h⟩

def JointGuard (P : Set (Finset α)) (R H : Finset α) (W : ι → α → ℝ) (L : ℝ) : Prop :=
  ∀ T ∈ residual P R, Disjoint T H →
    ∃ U ∈ residual P R, U ⊆ H ∧ ∀ i, L * (∑ x ∈ T, W i x) ≤ ∑ x ∈ U, W i x

theorem joint_guard_exists (h : System P) (hW : ∀ i, Controlled P (W i))
    (h0 : ∀ i x, 0 ≤ W i x) (R : Finset α) (hL : 0 < L) :
    ∃ H, JointGuard P R H W L := by
  have sub (I : Finset ι) :
      ∃ H : Finset α, ∀ T ∈ residual P R, live W T = I → Disjoint T H →
        ∃ U ∈ residual P R, U ⊆ H ∧ ∀ i, L * (∑ x ∈ T, W i x) ≤ ∑ x ∈ U, W i x := by
    by_cases hs : ∃ U ∈ residual P R, live W U = I
    · obtain ⟨U,hu,rfl⟩ := hs
      choose F hF using live_bound hW hL U
      refine ⟨U ∪ Finset.univ.biUnion F,?_⟩
      intro T ht he hd
      refine ⟨U,hu,Finset.subset_union_left,?_⟩
      intro i
      have hh := hd.mono_right ((Finset.subset_biUnion_of_mem F (Finset.mem_univ i)).trans
        Finset.subset_union_right)
      rcases hF i T (residual_sub h ht) hh with hb|hi
      · exact hb
      rw [← he] at hi
      have hn : (∑ x ∈ T, W i x) ≤ 0 :=
        le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
      exact (mul_nonpos_of_nonneg_of_nonpos hL.le hn).trans
        (Finset.sum_nonneg fun x _ => h0 i x)
    exact ⟨∅,fun T ht he _ => (hs ⟨T,ht,he⟩).elim⟩
  choose H hH using sub
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro T ht hd
  have hsub := Finset.subset_biUnion_of_mem H (Finset.mem_univ (live W T))
  obtain ⟨U,hu,hU,he⟩ := hH _ T ht rfl (hd.mono_right hsub)
  exact ⟨U,hu,hU.trans hsub,he⟩

end ChainOptima

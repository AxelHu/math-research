import ChainOptima.JointGuard

/-! One finite family dominates all feasible sets in every coordinate,
with an arbitrarily prescribed multiplicative gain off the finite set. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {R H : Finset α}
    {W : ι → α → ℝ} {L : ℝ}

def JointReduction (P : Set (Finset α)) (F : Finset α) (W : ι → α → ℝ) (L : ℝ) : Prop :=
  ∀ T ∈ P, ∃ U ∈ P, U ⊆ F ∧ ∀ i,
    (∑ x ∈ T, boost F L (W i) x) ≤ ∑ x ∈ U, W i x

theorem joint_step (h : System P) (hL : 1 ≤ L) (h0 : ∀ i x, 0 ≤ W i x)
    (hg : JointGuard P R H W L)
    (ih : ∀ x ∈ allowed P R, ∃ G, JointReduction (residual P (insert x R)) G W L) :
    ∃ F, JointReduction (residual P R) F W L := by
  have hb (x : α) : ∃ G, x ∈ allowed P R → JointReduction (residual P (insert x R)) G W L := by
    by_cases hx : x ∈ allowed P R
    · obtain ⟨D,hD⟩ := ih x hx
      exact ⟨D,fun _ => hD⟩
    exact ⟨∅,fun he => (hx he).elim⟩
  choose D hD using hb
  let F := H ∪ H.biUnion D
  have hsub : H ⊆ F := Finset.subset_union_left
  refine ⟨F,?_⟩
  intro T hT
  by_cases hd : Disjoint T H
  · obtain ⟨U,hU,hu,he⟩ := hg T hT hd
    refine ⟨U,hU,hu.trans hsub,?_⟩
    intro i
    have hh := he i
    rw [Finset.mul_sum] at hh
    refine le_trans (Finset.sum_le_sum ?_) hh
    intro x hx
    exact (boost_anti hL (h0 i) hsub x).trans_eq
      (if_neg (Finset.disjoint_left.mp hd hx))
  obtain ⟨x,hx,hH⟩ := Finset.not_disjoint_iff.mp hd
  have hA := residual_allowed h hT hx
  obtain ⟨U,hU,hu,he⟩ := hD x hA _ (residual_erase hT hx)
  obtain ⟨hU',hn⟩ := residual_restore hA hU
  have hs : D x ⊆ F := (Finset.subset_biUnion_of_mem D hH).trans Finset.subset_union_right
  refine ⟨insert x U,hU',Finset.insert_subset_iff.mpr ⟨hsub hH,hu.trans hs⟩,?_⟩
  intro i
  rw [← Finset.add_sum_erase T _ hx,Finset.sum_insert hn]
  have hv : boost F L (W i) x = W i x := if_pos (hsub hH)
  rw [hv]
  exact add_le_add le_rfl ((Finset.sum_le_sum (fun y _ => boost_anti hL (h0 i) hs y)).trans (he i))

theorem joint_reduction [Finite ι] (h : System P) (hW : ∀ i, Controlled P (W i))
    (h0 : ∀ i x, 0 ≤ W i x) (hL : 1 ≤ L) : ∃ F, JointReduction P F W L := by
  letI := Fintype.ofFinite ι
  have aux (R : Finset α) : ∃ F, JointReduction (residual P R) F W L := by
    induction R using h.wf.induction with
    | h R ih =>
      obtain ⟨H,hH⟩ := joint_guard_exists h hW h0 R (zero_lt_one.trans_le hL)
      exact joint_step h hL h0 hH fun x hx => ih _ (further_insert hx)
  have he : residual P ∅ = P := by ext T; simp [residual]
  simpa only [he] using aux ∅

end ChainOptima

import ChainOptima.Subfamily

/-! A partially well ordered score set and finite Pareto realizations
without any uniform cardinality bound on the feasible sets. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {P Q : Set (Finset α)} {F : Finset α} {W : ι → α → ℝ}
    {f : α → ℝ} {L : ℝ}

theorem scalar_max (h : System P) (hs : Q ⊆ P) (hne : Q.Nonempty)
    (hf : Controlled P f) (h0 : ∀ x, 0 ≤ f x) :
    ∃ T ∈ Q, ∀ U ∈ Q, (∑ x ∈ U, f x) ≤ ∑ x ∈ T, f x := by
  obtain ⟨F,hF⟩ := joint_subfamily h hs (W := fun _ : Unit => f)
    (fun _ => hf) (fun _ => h0) (L := 1) le_rfl
  let A := F.powerset.filter (· ∈ Q)
  have aux (U) (hU : U ∈ Q) : ∃ T ∈ A, (∑ x ∈ U, f x) ≤ ∑ x ∈ T, f x := by
    obtain ⟨T,ht,hT,he⟩ := hF U hU
    refine ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,ht⟩,?_⟩
    simpa only [boost_sum,sub_self,zero_mul,add_zero] using he ()
  obtain ⟨U,hU⟩ := hne
  obtain ⟨T,ht,_⟩ := aux U hU
  obtain ⟨V,hV,hv⟩ := A.exists_max_image (fun S => ∑ x ∈ S, f x) ⟨T,ht⟩
  refine ⟨V,(Finset.mem_filter.mp hV).2,?_⟩
  intro S hS
  obtain ⟨R,hR,he⟩ := aux S hS
  exact he.trans (hv R hR)

theorem scalar_pwo (h : System P) (hf : Controlled P f) (h0 : ∀ x, 0 ≤ f x) :
    ((fun T => -(∑ x ∈ T, f x)) '' P).IsPWO := by
  apply Set.partiallyWellOrderedOn_iff_exists_lt.mpr
  intro z hz
  choose U hU hu using hz
  obtain ⟨_,⟨n,rfl⟩,he⟩ := scalar_max h (Set.range_subset_iff.mpr hU)
    (Set.range_nonempty U) hf h0
  refine ⟨n,n+1,Nat.lt_succ_self _,?_⟩
  rw [← hu,← hu (n+1)]
  exact neg_le_neg (he _ (Set.mem_range_self _))

theorem joint_pwo [Finite ι] (h : System P) (hs : Q ⊆ P)
    (hW : ∀ i, Controlled P (W i)) (h0 : ∀ i x, 0 ≤ W i x) :
    ((costs W) '' Q).IsPWO := by
  apply (Set.IsPWO.pi (fun i => scalar_pwo h (hW i) (h0 i))).mono
  rintro _ ⟨T,ht,rfl⟩
  exact fun _ _ => ⟨T,hs ht,rfl⟩

theorem joint_pareto [Finite ι] (h : System P) (hs : Q ⊆ P)
    (hW : ∀ i, Controlled P (W i)) (h0 : ∀ i x, 0 ≤ W i x) :
    (frontier W Q).Finite ∧ (ParetoSets W Q).Finite := by
  constructor
  · apply (setOf_minimal_antichain (· ∈ (costs W) '' Q)).finite_of_partiallyWellOrderedOn
    exact (joint_pwo h hs hW h0).mono (fun _ hv => hv.1)
  obtain ⟨F,hF⟩ := joint_subfamily h hs hW h0 one_le_two
  refine F.powerset.finite_toSet.subset ?_
  rintro T ⟨ht,ha,hv⟩
  obtain ⟨U,hu,_,he⟩ := hF T ht
  have hb (i) : (∑ x ∈ T, W i x) + (∑ x ∈ T \ F, W i x) ≤ ∑ x ∈ U, W i x := by
    simpa only [boost_sum,show (2:ℝ)-1 = 1 by ring,one_mul] using he i
  have hm : costs W U ≤ costs W T := fun i => neg_le_neg
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => h0 i x)).trans (hb i))
  have hr := hv.2 (Set.mem_image_of_mem _ hu) hm
  refine Finset.mem_powerset.mpr ?_
  intro x hx
  obtain ⟨i,hi⟩ := ha x hx
  by_contra hn
  have hp := Finset.sum_pos' (s := T \ F) (f := W i)
    (fun y _ => h0 i y) ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩,hi⟩
  exact (lt_add_of_pos_right _ hp).not_ge ((hb i).trans (neg_le_neg_iff.mp (hr i)))

end ChainOptima

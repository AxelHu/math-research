import ChainOptima.Guard

/-! A single finite set controls a whole real span, with an arbitrary
multiplicative safety margin outside that set. Signs of the coefficients
are unrestricted. The weight itself is assumed to be nonnegative. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {F G H R : Finset α} {P : Set (Finset α)} {f : α → ℝ}
    {S : Finset ι} {W : ι → α → ℝ} {L : ℝ}

def boost (F : Finset α) (L : ℝ) (f : α → ℝ) (x : α) :=
  if x ∈ F then f x else L * f x

theorem boost_anti (hL : 1 ≤ L) (hf : ∀ x, 0 ≤ f x) (h : G ⊆ F) (x : α) :
    boost F L f x ≤ boost G L f x := by
  by_cases hx : x ∈ G
  · simp [boost,hx,h hx]
  by_cases hx' : x ∈ F
  · simp only [boost,if_pos hx',if_neg hx]
    exact le_mul_of_one_le_left (hf _) hL
  simp [boost,hx,hx']

theorem boost_sum (F T : Finset α) (L : ℝ) (f : α → ℝ) :
    (∑ x ∈ T, boost F L f x) = (∑ x ∈ T, f x) + (L-1)*(∑ x ∈ T \ F, f x) := by
  have ht : T \ F = T.filter (fun x => x ∉ F) := by ext x; simp
  rw [ht,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ F
  · simp [boost,hx]
  simp [boost,hx]
  ring

def Reduces (P : Set (Finset α)) (F : Finset α) (S : Finset ι)
    (W : ι → α → ℝ) (L : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∀ x, 0 ≤ spanValue S W a x) → ∀ T ∈ P,
    ∃ U ∈ P, U ⊆ F ∧ (∑ x ∈ T, boost F L (spanValue S W a) x) ≤ ∑ x ∈ U, spanValue S W a x

theorem reduce_step (h : System P) (hL : 1 ≤ L) (hg : Guard P R H S W L)
    (ih : ∀ x ∈ allowed P R, ∃ G, Reduces (residual P (insert x R)) G S W L) :
    ∃ F, Reduces (residual P R) F S W L := by
  have hb (x : α) : ∃ G, x ∈ allowed P R → Reduces (residual P (insert x R)) G S W L := by
    by_cases hx : x ∈ allowed P R
    · obtain ⟨D,hD⟩ := ih x hx
      exact ⟨D,fun _ => hD⟩
    exact ⟨∅,fun he => (hx he).elim⟩
  choose D hD using hb
  let F := H ∪ H.biUnion D
  have hsub : H ⊆ F := Finset.subset_union_left
  refine ⟨F,?_⟩
  intro a ha T hT
  by_cases hd : Disjoint T H
  · obtain ⟨U,hU,hu,he⟩ := hg a ha T hT hd
    refine ⟨U,hU,hu.trans hsub,?_⟩
    rw [Finset.mul_sum] at he
    refine le_trans (Finset.sum_le_sum ?_) he
    intro x hx
    exact (boost_anti hL ha hsub x).trans_eq
      (if_neg (Finset.disjoint_left.mp hd hx))
  obtain ⟨x,hx,hH⟩ := Finset.not_disjoint_iff.mp hd
  have hA := residual_allowed h hT hx
  obtain ⟨U,hU,hu,he⟩ := hD x hA a ha _ (residual_erase hT hx)
  obtain ⟨hU',hn⟩ := residual_restore hA hU
  have hs : D x ⊆ F := (Finset.subset_biUnion_of_mem D hH).trans Finset.subset_union_right
  refine ⟨insert x U,hU',Finset.insert_subset_iff.mpr ⟨hsub hH,hu.trans hs⟩,?_⟩
  rw [← Finset.add_sum_erase T _ hx,Finset.sum_insert hn]
  have hv : boost F L (spanValue S W a) x = spanValue S W a x := if_pos (hsub hH)
  rw [hv]
  exact add_le_add le_rfl ((Finset.sum_le_sum (fun y _ => boost_anti hL ha hs y)).trans he)

theorem system_reduction (h : System P) (S : Finset ι) (hw : ∀ i, Controlled P (W i))
    (hL : 1 ≤ L) : ∃ F, Reduces P F S W L := by
  have aux (R : Finset α) (hr : R ∈ P) : ∃ F, Reduces (residual P R) F S W L := by
    induction R using h.wf.induction with
    | h R ih =>
      obtain ⟨H,hH⟩ := guard_exists h hr hw S (zero_lt_one.trans_le hL)
      exact reduce_step h hL hH fun x hx => ih _ (further_insert hx) hx.2
  have he : residual P ∅ = P := by ext T; simp [residual]
  simpa only [he] using aux ∅ h.empty

end ChainOptima

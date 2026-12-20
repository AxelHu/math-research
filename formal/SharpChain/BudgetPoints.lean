import SharpChain.BudgetRecursion

/-! Counting only strictly positive interior support and passing from
a score to the bound for a genuine best chain. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {w : α → ℝ} {S : Finset α} {q n : ℕ} {D : ℝ}

/-- The endpoints are free in both the budget and the objective. -/
def internalSupport (S : Finset α) (w : α → ℝ) : Finset α :=
  S.filter fun x => x ≠ ⊥ ∧ x ≠ ⊤ ∧ 0 < w x

theorem internal_scale {t : ℝ} (ht : 0 < t) (S : Finset α) (w : α → ℝ) :
    internalSupport S (fun x => t*w x) = internalSupport S w := by
  ext x
  simp only [internalSupport, Finset.mem_filter, mul_pos_iff_of_pos_left ht]

theorem extend_internal (hw : ∀ x, 0 ≤ w x) (h : ScoreLE (internalSupport S w) w D) :
    ScoreLE S w D := by
  let U := internalSupport S w
  obtain ⟨T,_,hc,he⟩ := h
  let K := S ∩ insert ⊥ (insert ⊤ T)
  have hu : U ⊆ S := Finset.filter_subset _ _
  have hlin : LinearSet K := fun _ _ hx hy =>
    hc.with_endpoints (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have ho : U \ T ⊆ S \ K := by
    intro x hx
    obtain ⟨hu',hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hs,hb,ht',_⟩ := Finset.mem_filter.mp hu'
    refine Finset.mem_sdiff.mpr ⟨hs,fun h => ?_⟩
    have hm := (Finset.mem_inter.mp h).2
    exact hn ((Finset.mem_insert.mp ((Finset.mem_insert.mp hm).resolve_left hb)).resolve_left ht')
  have hout : ∑ x ∈ U \ T, w x = ∑ x ∈ S \ K, w x := by
    refine Finset.sum_subset ho ?_
    intro x hx hn
    obtain ⟨hs,hk⟩ := Finset.mem_sdiff.mp hx
    have hnot : x ∉ insert ⊥ (insert ⊤ T) := fun h => hk (Finset.mem_inter.mpr ⟨hs,h⟩)
    simp only [Finset.mem_insert,not_or] at hnot
    exact le_antisymm (le_of_not_gt (fun hw' => hn (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hs,hnot.1,hnot.2.1,hw'⟩,hnot.2.2⟩))) (hw x)
  refine ⟨K,Finset.inter_subset_left,hlin,?_⟩
  rw [← hout]
  exact (sub_le_sub_left (cross_subset hu hw) _).trans he

theorem budget_positive (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x) (hq : 19221 ≤ q)
    (hd : 2 ≤ r ⊤-r ⊥) (hn : (internalSupport S w).card ≤ n) :
    ScoreLE S w (supportBound q (r ⊤-r ⊥) n) := by
  apply extend_internal hw
  exact score_mono (budget_score hr hw hq bot_le hd (fun _ _ => ⟨bot_le,le_top⟩))
    (support_mono hn _ _)

/-- The total support inequality for any integer slope parameter q. -/
theorem total_support (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x) (hq : 19221 ≤ q)
    (hd : 2 ≤ r ⊤-r ⊥) (hn : (internalSupport S w).card ≤ n) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤ supportBound q (r ⊤-r ⊥) n * crossMass S S w := by
  apply score_to_distance (support_pos hq hd n) hw
  intro t ht
  refine budget_positive hr (fun x => mul_nonneg ht.le (hw x)) hq hd ?_
  rwa [internal_scale ht]

end SharpChain.Profile

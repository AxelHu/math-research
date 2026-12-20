import SharpChain.SeparatorUniform
import SharpChain.Sharp

/-! The score is 2 times the minimum outside mass minus the ordered
incomparable mass. Deleting a point with row mass at least one can
only increase this score, so no compactness argument is needed. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
universe u
variable {α : Type u} [PartialOrder α] {A B S : Finset α} {w : α → ℝ} {D E : ℝ}

/-- A chain witnessing the upper bound on the score. -/
def ScoreLE (S : Finset α) (w : α → ℝ) (D : ℝ) : Prop :=
  ∃ T ⊆ S, LinearSet T ∧ 2 * (∑ x ∈ S \ T, w x) - crossMass S S w ≤ D

theorem score_mono (h : ScoreLE S w D) (he : D ≤ E) : ScoreLE S w E := by
  obtain ⟨T,ht,hc,hb⟩ := h
  exact ⟨T,ht,hc,hb.trans he⟩

theorem best_on (S : Finset α) (w : α → ℝ) :
    ∃ K ⊆ S, LinearSet K ∧ ∀ T ⊆ S, LinearSet T →
      ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x := by
  let L := S.powerset.filter LinearSet
  have h0 : (∅ : Finset α) ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),fun _ _ hx _ => (Finset.notMem_empty _ hx).elim⟩
  obtain ⟨K,hK,h⟩ := L.exists_min_image (fun T => ∑ x ∈ S \ T, w x) ⟨∅,h0⟩
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hK
  exact ⟨K,Finset.mem_powerset.mp hs,hc,
    fun T ht hc' => h T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hc'⟩)⟩

theorem score_erase {x : α} (hx : x ∈ S) (hw : 0 ≤ w x)
    (hm : 1 ≤ chainConflict S w x) (h : ScoreLE (S.erase x) w D) :
    ScoreLE S w D := by
  obtain ⟨T,ht,hc,hb⟩ := h
  refine ⟨T,ht.trans (Finset.erase_subset _ _),hc,?_⟩
  rw [outside_erase hx ht, crossMass_erase hx]
  linarith only [hb, mul_le_mul_of_nonneg_left hm hw]

/-- The row constraint can be obtained by deletions alone. -/
theorem prune (hw : ∀ x, 0 ≤ w x)
    (h : ∀ U ⊆ S, (∀ x ∈ U, chainConflict U w x < 1) → ScoreLE U w D) :
    ScoreLE S w D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hm : ∀ x ∈ S, chainConflict S w x < 1
    · exact h S (Finset.Subset.refl _) hm
    push Not at hm
    obtain ⟨x,hx,hc⟩ := hm
    exact score_erase hx (hw x) hc
      (ih _ (Finset.erase_ssubset hx) fun U hu => h U (hu.trans (Finset.erase_subset _ _)))

theorem cross_subset (hs : A ⊆ S) (hw : ∀ x, 0 ≤ w x) :
    crossMass A A w ≤ crossMass S S w := by
  rw [crossMass_conflict, crossMass_conflict]
  refine le_trans (Finset.sum_le_sum (s := A) (fun x _ =>
    mul_le_mul_of_nonneg_left (chainConflict_mono hs (fun y _ => hw y) x) (hw x))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
    mul_nonneg (hw x) (Finset.sum_nonneg fun y _ => hw y)

theorem score_split (hd : Disjoint A B) (ho : ∀ x ∈ A, ∀ y ∈ B, x ≤ y)
    (ha : ScoreLE A w D) (hb : ScoreLE B w E) :
    ScoreLE (A ∪ B) w (D+E) := by
  obtain ⟨T,ht,hc,hat⟩ := ha
  obtain ⟨U,hu,he,hbu⟩ := hb
  refine ⟨T ∪ U,Finset.union_subset_union ht hu,?_,?_⟩
  · intro x y hx hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hc hx hy
    · exact Or.inl (ho x (ht hx) y (hu hy))
    · exact Or.inr (ho y (ht hy) x (hu hx))
    · exact he hx hy
  have hc0 : crossMass A B w = 0 := by
    rw [crossMass_eq]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      if_neg fun hn => hn.2 (ho x hx y hy)
  have ha' := Finset.sum_sdiff ht (f := w)
  have hb' := Finset.sum_sdiff hu (f := w)
  have hs := Finset.sum_sdiff (Finset.union_subset_union ht hu) (f := w)
  rw [Finset.sum_union hd, Finset.sum_union (hd.mono ht hu)] at hs
  rw [crossMass_union hd, crossMass_comm A, crossMass_union hd,
    crossMass_comm B (A ∪ B), crossMass_union hd, crossMass_comm B A, hc0]
  linarith only [ha',hb',hs,hat,hbu]

end SharpChain.Profile

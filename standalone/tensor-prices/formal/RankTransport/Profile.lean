module
public import RankTransport.Greedy

/-!
# The simultaneous rank function

For a fixed row order, a row independent of its predecessors on some
columns remains so when more columns become available. Its first
threshold can be read off from one of the actual columns.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K R C : Type*} [Field K]

def rowVec (A : Matrix R C K) (U : Finset C) (r : R) : U → K :=
  fun c => A r c.val

def rectangle (A : Matrix R C K) (S : Finset R) (U : Finset C) : Matrix S U K :=
  Matrix.of fun r c => A r.val c.val

lemma rectangular_rank (A : Matrix R C K) (S : Finset R) (U : Finset C) :
    (rectangle A S U).rank = finrank K (span K (rowVec A U '' (S : Set R))) := by
  rw [← Matrix.finrank_span_range_row, ← Set.range_domRestrict]
  rfl

lemma more_columns {T : Type*} [LinearOrder T] (A : Matrix R C K)
    {U W : Finset C} (h : U ⊆ W) (f : R → T) (r : R)
    (hf : Fresh K (rowVec A U) f r) : Fresh K (rowVec A W) f r := by
  let L : (W → K) →ₗ[K] (U → K) :=
    LinearMap.pi fun c => LinearMap.proj ⟨c.val,h c.property⟩
  intro hr
  apply hf
  have hm : L (rowVec A W r) ∈
      (span K (rowVec A W '' {i | f i < f r})).map L :=
    Submodule.mem_map.mpr ⟨_,hr,rfl⟩
  rw [map_span,Set.image_image] at hm
  exact hm

variable [Fintype R] [Fintype C]

def priority (b : R → ℝ) (i : R) : Lex (ℝ × Fin (Fintype.card R)) :=
  toLex (b i, Fintype.equivFin R i)

lemma priority_inj (b : R → ℝ) : Function.Injective (priority b) :=
  fun _ _ h => (Fintype.equivFin R).injective (congrArg Prod.snd (toLex.injective h))

lemma priority_order (b : R → ℝ) {i j : R} (h : priority b i < priority b j) : b i ≤ b j := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨h,_⟩
  · exact le_of_lt h
  exact le_of_eq h

def heavy (s : C → ℝ) (t : ℝ) := univ.filter (fun c => t ≤ s c)

lemma heavy_anti (s : C → ℝ) {t u : ℝ} (h : t ≤ u) : heavy s u ⊆ heavy s t := by
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hc).2⟩

def visible (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R) (t : ℝ) :=
  Fresh K (rowVec A (heavy s t)) (priority b) r

lemma visible_anti (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R)
    {t u : ℝ} (h : t ≤ u) (hi : visible A b s r u) : visible A b s r t :=
  more_columns A (heavy_anti s h) _ _ hi

def levels (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R) : Finset ℝ :=
  insert 0 (univ.filter (fun c : C => visible A b s r (s c)) |>.image s)

def strength (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R) :=
  (levels A b s r).max' ⟨0,mem_insert_self _ _⟩

lemma strength_iff (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R)
    (t : ℝ) (ht : 0 < t) : t ≤ strength A b s r ↔ visible A b s r t := by
  constructor
  · intro h
    have hmem : strength A b s r ∈ levels A b s r := max'_mem _ _
    rcases mem_insert.mp hmem with he|he
    · exact False.elim ((ht.trans_le h).ne he.symm)
    obtain ⟨c,hc,hc'⟩ := mem_image.mp he
    exact visible_anti A b s r (h.trans_eq hc'.symm) (mem_filter.mp hc).2
  intro hr
  have hn : (heavy s t).Nonempty := by
    by_contra he
    have hzero : rowVec A (heavy s t) r = 0 := by
      funext c; exact False.elim (he ⟨_,c.property⟩)
    exact hr (by rw [hzero]; exact zero_mem _)
  obtain ⟨c,hc,hm⟩ := exists_min_image _ s hn
  have hcc : t ≤ s c := (mem_filter.mp hc).2
  have he : heavy s (s c) = heavy s t := Subset.antisymm (heavy_anti s hcc)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hm i hi⟩)
  have hv : visible A b s r (s c) := by unfold visible; rw [he]; exact hr
  exact hcc.trans (le_max' _ _ (mem_insert_of_mem
    (mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _,hv⟩, rfl⟩)))

def rankAt (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (p t : ℝ) :=
  (rectangle A (univ.filter (fun r => b r ≤ p)) (heavy s t)).rank

/-- Every rectangle in the two-parameter profile, with one shared set
of threshold pairs. This also covers thresholds at ties. -/
theorem rank_profile (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (p t : ℝ)
    (ht : 0 < t) :
    rankAt A b s p t = #{r | b r ≤ p ∧ t ≤ strength A b s r} := by
  rw [rankAt, rectangular_rank, greedy_dim _ (priority b) (priority_inj b)]
  · simp only [filter_filter, strength_iff A b s _ t ht, visible]
  intro j hj i hi
  exact mem_filter.mpr ⟨mem_univ _,(priority_order b hi).trans (mem_filter.mp hj).2⟩

end
end PhasePrices.RankTransport

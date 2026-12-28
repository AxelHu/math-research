import ToleranceClocks.Weights

/-!
# Presentations for one-collapsible complexes

A singleton pivot cuts the Boolean lattice into two intervals. On its
positive side the largest outsider from the unique maximal face is
enough information. The negative side uses the smaller collapse.
-/
noncomputable section
namespace ToleranceBundle
open Finset ToleranceTrees ToleranceClocks
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {S T a b : Finset V}
  {K : Family V}

def price (b : Finset V) (x : V) : ℕ :=
  if x ∈ b then 0 else (Fintype.equivFin V x).val + 1

def last (b S : Finset V) := S.sup (price b)

lemma cheap_iff : last b S = 0 ↔ S ⊆ b := by
  rw [last, ← Nat.le_zero, Finset.sup_le_iff]
  constructor
  · intro h x hx
    by_contra e
    simpa [price,e] using h x hx
  intro h x hx
  simp [price,h hx]

lemma last_box (b S : Finset V) :
    ∃ L U : Finset V, (∀ T, last b T = last b S ↔ L ⊆ T ∧ T ⊆ U) ∧
      (S ⊆ b → #L = 0) ∧ #L ≤ 1 := by
  by_cases h : S ⊆ b
  · refine ⟨∅,b,?_,by simp,by simp⟩
    intro T
    simp only [cheap_iff.mpr h,cheap_iff,empty_subset,true_and]
  have nz := mt cheap_iff.mp h
  have hn : S.Nonempty := nonempty_iff_ne_empty.mpr fun he => h (he ▸ empty_subset _)
  obtain ⟨x,hx,ex⟩ := exists_mem_eq_sup S hn (price b)
  change last b S = price b x at ex
  have hxb : x ∉ b := by
    intro hh
    exact nz (ex.trans (by simp [price,hh]))
  refine ⟨{x},univ.filter fun y => price b y ≤ last b S,?_,fun hs => (h hs).elim,by simp⟩
  intro T
  constructor
  · intro e
    have ht : T.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he
      exact nz (e.symm.trans (cheap_iff.mpr (he ▸ empty_subset _))))
    obtain ⟨y,hy,ey⟩ := exists_mem_eq_sup T ht (price b)
    change last b T = price b y at ey
    have hyb : y ∉ b := by
      intro hh
      exact nz (e.symm.trans (ey.trans (by simp [price,hh])))
    have he : price b x = price b y := ex.symm.trans (e.symm.trans ey)
    have eq : x = y := (Fintype.equivFin V).injective
      (Fin.ext (by simpa [price,hxb,hyb] using he))
    refine ⟨singleton_subset_iff.mpr (eq.symm ▸ hy),?_⟩
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(le_sup (f:=price b) hz).trans e.le⟩
  rintro ⟨hl,hu⟩
  exact le_antisymm (Finset.sup_le_iff.mpr fun _ hy => (mem_filter.mp (hu hy)).2)
    (ex.le.trans (le_sup (f:=price b) (singleton_subset_iff.mp hl)))

def extend (c : Clock V) (a b S : Finset V) :=
  if a ⊆ S then (univ.sup c.score + 1) + last b S else c.score S

lemma extend_mono (c : Clock V) (a b : Finset V) : Monotone (extend c a b) := by
  intro S T hs
  by_cases h : a ⊆ S
  · rw [extend,if_pos h,extend,if_pos (h.trans hs)]
    exact Nat.add_le_add_left (sup_mono hs) _
  rw [extend,if_neg h,extend]
  split
  · have := le_sup (f:=c.score) (mem_univ S)
    omega
  exact c.mono hs

lemma same_high (c : Clock V) (b : Finset V) (hs : a ⊆ S) (T : Finset V) :
    extend c a b T = extend c a b S ↔ a ⊆ T ∧ last b T = last b S := by
  rw [extend,extend,if_pos hs]
  split
  · rename_i ht
    simp only [ht,true_and,add_right_inj]
  rename_i ht
  have := le_sup (f:=c.score) (mem_univ T)
  simp only [ht,false_and,iff_false]
  omega

lemma same_low (c : Clock V) (b : Finset V) (hs : ¬a ⊆ S) (T : Finset V) :
    extend c a b T = extend c a b S ↔ ¬a ⊆ T ∧ c.score T = c.score S := by
  rw [extend,extend,if_neg hs]
  split
  · rename_i ht
    have := le_sup (f:=c.score) (mem_univ S)
    simp only [ht,not_true_eq_false,false_and,iff_false]
    omega
  rename_i ht
  simp [ht]

lemma stitch (hk : Closed K) (size : #a ≤ 1) (free : Free K a b)
    (h : Presented (cut K a) 1) : Presented K 1 := by
  obtain ⟨c,hc⟩ := h
  apply build hk (extend c a b) (extend_mono c a b)
  · intro S hs T e
    by_cases hS : a ⊆ S
    · have eq := ((same_high c b hS T).mp e).2
      exact hk (cheap_iff.mp (eq.trans (cheap_iff.mpr (free.2.2 S hs hS)))) free.2.1
    exact (mem_filter.mp (hc.stable S (mem_filter.mpr ⟨hs,hS⟩) T
      ((same_low c b hS T).mp e).2)).1
  intro S
  by_cases hs : a ⊆ S
  · obtain ⟨L,U,hf,hl,hu⟩ := last_box b S
    refine ⟨a ∪ L,U,?_,?_,(card_union_le _ _).trans (by omega)⟩
    · intro T
      rw [same_high c b hs,hf,union_subset_iff,and_assoc]
    intro hkS
    have := hl (free.2.2 _ hkS hs)
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨v,hv⟩ := not_subset.mp hs
  have he : a = {v} := eq_singleton_iff_unique_mem.mpr
    ⟨hv.1,fun x hx => card_le_one.mp size x hx v hv.1⟩
  refine ⟨c.lo (c.score S),(c.hi (c.score S)).erase v,?_,
    fun hS => hc.cheap S (mem_filter.mpr ⟨hS,hs⟩),hc.cost S⟩
  intro T
  rw [same_low c b hs,c.read,subset_erase,he,singleton_subset_iff]
  tauto

theorem one_clock (hk : Closed K) (hc : Collapses 1 K) : Presented K 1 := by
  induction hc with
  | empty =>
    apply build hk (fun _ => (0 : ℕ)) monotone_const
    · simp
    intro S
    exact ⟨∅,univ,by simp⟩
  | step ha hf _ ih => exact stitch hk ha hf (ih (hk.cut _))

end ToleranceBundle

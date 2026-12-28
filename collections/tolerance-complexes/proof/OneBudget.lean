import IncidenceBridge
import ToleranceClocks.Weights

/-!
# A common budget of one with arbitrary nonnegative integer costs

Cost zero gives a restriction followed by coning. The labels of cost
one are exactly the authorized deletions in the resulting family.
-/
noncomputable section
namespace ToleranceBundle
open Finset ToleranceTrees TolerancePairs ToleranceClocks LerayColours
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]
  {K : ToleranceTrees.Family V} {Z S : Finset V} {d : ℕ}

def ignoreSet (Z : Finset V) (K : ToleranceTrees.Family V) :=
  univ.filter (fun S : Finset V => S \ Z ∈ K)

@[simp] lemma mem_ignore : S ∈ ignoreSet Z K ↔ S \ Z ∈ K := by simp [ignoreSet]

lemma ignore_closed (hk : Closed K) (Z : Finset V) : Closed (ignoreSet Z K) := by
  intro S T h ht
  apply mem_ignore.mpr
  refine hk ?_ (mem_ignore.mp ht)
  intro i hi
  exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩

theorem ignore_collapse (hk : Closed K) (hc : Collapses d K) (Z : Finset V) :
    Collapses d (ignoreSet Z K) := by
  induction hc with
  | empty =>
    rw [show ignoreSet Z (∅ : ToleranceTrees.Family V) = ∅ by ext; simp]
    exact .empty
  | @step K a b ha hf _ ih =>
    have hi := ih (hk.cut a)
    by_cases hn : ∀ i ∈ a, i ∉ Z
    · have hsub (S : Finset V) : a ⊆ S \ Z ↔ a ⊆ S :=
        ⟨fun h => h.trans sdiff_subset,fun h i hx => mem_sdiff.mpr ⟨h hx,hn i hx⟩⟩
      refine Collapses.step (b:=b ∪ Z) ha ⟨hf.1.trans subset_union_left,?_,?_⟩ ?_
      · apply mem_ignore.mpr
        refine hk ?_ hf.2.1
        intro i hi
        exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_right (mem_sdiff.mp hi).2
      · intro S hS hs i h
        by_cases hz : i ∈ Z
        · exact mem_union_right _ hz
        exact mem_union_left _ (hf.2.2 _ (mem_ignore.mp hS) ((hsub S).mpr hs)
          (mem_sdiff.mpr ⟨h,hz⟩))
      rwa [show cut (ignoreSet Z K) a = ignoreSet Z (cut K a) by
        ext S
        simp only [cut,mem_filter,mem_ignore,hsub]]
    have hs (S : Finset V) : ¬a ⊆ S \ Z :=
      fun h => hn (fun _ hx => (mem_sdiff.mp (h hx)).2)
    rwa [show ignoreSet Z K = ignoreSet Z (cut K a) by
      ext S
      simp only [cut,mem_ignore,mem_filter,hs,not_false_eq_true,and_true]]

theorem ignore_leray {k : Type*} [Field k] (hk : Closed K) (hr : Leray k (faces K) d)
    (Z : Finset V) : Leray k (faces (ignoreSet Z K)) d := by
  intro X n hn
  rcases eq_empty_or_nonempty (X ∩ Z) with he|⟨i,hi⟩
  · have e : faces (ignoreSet Z K) ∩ box X = faces K ∩ box X := by
      ext S
      change (S ∈ ignoreSet Z K ∧ S ⊆ X) ↔ (S ∈ K ∧ S ⊆ X)
      by_cases hs : S ⊆ X
      · have hd : Disjoint S Z := (disjoint_iff_inter_eq_empty.mpr he).mono_left hs
        rw [mem_ignore,sdiff_eq_self_of_disjoint hd]
      simp [hs]
    rw [e]
    exact hr _ _ hn
  apply Toggle.van ((lower (ignore_closed hk Z)).middle.inter (Lower.box X).middle) (x:=i)
  intro S
  have hx := (mem_inter.mp hi).1
  have hz := (mem_inter.mp hi).2
  have e : insert i S \ Z = S \ Z := by
    ext j
    by_cases h : j = i
    · simp [h,hz]
    simp [h]
  change (insert i S ∈ ignoreSet Z K ∧ insert i S ⊆ X) ↔ (S ∈ ignoreSet Z K ∧ S ⊆ X)
  simp [e,insert_subset_iff,hx]

def freeLabels (w : V → ℕ) := univ.filter (fun i => w i = 0)
def unitLabels (w : V → ℕ) := univ.filter (fun i => w i = 1)

lemma bill (w : V → ℕ) (S : Finset V) :
    ∑ j ∈ S \ (S \ freeLabels w), w j = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  by_contra hn
  exact h' (mem_sdiff.mpr ⟨h,by simp [freeLabels,hn]⟩)

theorem budget_one (hk : Closed K) (w : V → ℕ) :
    weighted w 1 K = allow (unitLabels w) (ignoreSet (freeLabels w) K) := by
  ext S
  rw [weighted,mem_filter,mem_allow]
  constructor
  · rintro ⟨_,U,hu,_,hb⟩
    by_cases h : S \ freeLabels w ⊆ U
    · exact .inl (mem_ignore.mpr (hk h hu))
    obtain ⟨i,hi,hout⟩ := not_subset.mp h
    obtain ⟨hS,hp⟩ := mem_sdiff.mp hi
    have hp' : w i ≠ 0 := by simpa [freeLabels] using hp
    have hs : w i ≤ 1 := by
      have hm := sum_le_sum_of_subset (f:=w)
        (singleton_subset_iff.mpr (show i ∈ S \ U from mem_sdiff.mpr ⟨hS,hout⟩))
      simpa using hm.trans hb
    refine .inr ⟨i,hS,by simp [unitLabels,show w i = 1 by omega],mem_ignore.mpr (hk ?_ hu)⟩
    intro j hj
    obtain ⟨hj,hp''⟩ := mem_sdiff.mp hj
    obtain ⟨hne,hjs⟩ := mem_erase.mp hj
    have hjp : w j ≠ 0 := by simpa [freeLabels] using hp''
    by_contra e
    have ht : ({j,i} : Finset V) ⊆ S \ U :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hjs,e⟩,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hS,hout⟩)⟩
    have hsum := (sum_le_sum_of_subset (f:=w) ht).trans hb
    rw [sum_pair hne] at hsum
    omega
  intro h
  refine ⟨mem_univ _,?_⟩
  rcases h with hs|⟨i,hi,hw,he⟩
  · exact ⟨_,mem_ignore.mp hs,sdiff_subset,(bill w S).le.trans (by decide)⟩
  refine ⟨_,mem_ignore.mp he,sdiff_subset.trans (erase_subset _ _),?_⟩
  have hw' : w i = 1 := (mem_filter.mp hw).2
  have him : i ∈ S \ (S.erase i \ freeLabels w) :=
    mem_sdiff.mpr ⟨hi,fun h' => notMem_erase _ _ (mem_sdiff.mp h').1⟩
  rw [← add_sum_erase _ _ him,hw']
  have hzero : ∑ j ∈ (S \ (S.erase i \ freeLabels w)).erase i, w j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨hjs,hn⟩ := mem_sdiff.mp hj
    by_contra e
    exact hn (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hjs⟩,by simp [freeLabels,e]⟩)
  rw [hzero,add_zero]

theorem weighted_two (hk : Closed K) (hc : Collapses 2 K) (w : V → ℕ) :
    Collapses 5 (weighted w 1 K) := by
  rw [budget_one hk]
  exact pairs (ignore_closed hk _) (ignore_collapse hk hc _) _

theorem weighted_leray {k : Type*} [Field k] (hk : Closed K)
    (hr : Leray k (faces K) d) (w : V → ℕ) :
    Leray k (faces (weighted w 1 K)) ((d+3)^2 / 4 - 1) := by
  rw [budget_one hk]
  exact leray_allowed (ignore_closed hk _) (ignore_leray hk hr _) _

end ToleranceBundle

import ToleranceClocks.Transfer
import TolerancePairs.Allowed

/-!
# One deletion restricted to a prescribed set of labels

Adapt the greedy selection of ToleranceClocks to the smaller pool of
deletions. Use its witness relation, ordering of tickets and intervals.
-/
noncomputable section
namespace ToleranceBundle.Permission
open Finset ToleranceClocks ToleranceTrees TolerancePairs
open scoped Classical

variable {V : Type} [DecidableEq V] {c : Clock V} {I J : Finset ℕ}
    {S T U D : Finset V} {C : Family V} {d i j : ℕ} {K : Family V}

def Pick (c : Clock V) (D S : Finset V) (I : Finset ℕ) :=
  ∀ i ∈ I, ∃ A ⊆ D, Witness 1 I c.lo i A ∧ c.score (S \ A) = i

def Final (c : Clock V) (D S : Finset V) (I : Finset ℕ) :=
  Pick c D S I ∧ ∀ A ⊆ D, #A ≤ 1 → ¬Covers I c.lo A

lemma Pick.list (h : Pick c D S I) : Listable c 1 S I := by
  intro i hi
  obtain ⟨A,_,ha⟩ := h _ hi
  exact ⟨A,ha⟩

lemma Final.misses (h : Final c D S I) (hu : U ⊆ D) (hu' : #U ≤ 1) :
    ∃ i ∈ I, Disjoint U (c.lo i) := by
  have hn := h.2 U hu hu'
  unfold Covers at hn
  push Not at hn
  simpa only [missed] using hn

lemma Pick.extend (h : Pick c D S I) (hu : U ⊆ D)
    (e : c.score (S \ U) = j) (hd : #U ≤ 1)
    (hc : Covers I c.lo U) (hl : ∀ i ∈ I, i < j) :
    Pick c D S (insert j I) := by
  have hh : Listable c 1 S {j} := by
    intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨U,⟨hd,own e,fun _ ht hne => (hne (mem_singleton.mp ht)).elim⟩,e⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi'
  · refine ⟨U,hu,⟨hd,own e,?_⟩,e⟩
    exact fun k hk ne => hc _ ((mem_insert.mp hk).resolve_left ne)
  obtain ⟨E,hE,hw,he⟩ := h _ hi'
  refine ⟨E,hE,⟨hw.1,hw.2.1,?_⟩,he⟩
  intro k hk ne
  rcases mem_insert.mp hk with rfl|hk
  · by_contra hn
    have h' := hh.obstruction (mem_singleton_self _) Subset.rfl (missed.mp hn)
    rw [he] at h'
    exact (hl _ hi').not_ge h'
  exact hw.2.2 _ hk ne

lemma search (h : Pick c D S I)
    (hc : ∀ A, A ∈ C ↔ A ⊆ D ∧ #A ≤ 1 ∧ Covers I c.lo A)
    (hl : ∀ U ∈ C, ∀ i ∈ I, i < c.score (S \ U)) :
    ∃ J, Final c D S J := by
  induction C using Finset.strongInductionOn generalizing I with
  | _ C ih =>
    rcases eq_empty_or_nonempty C with rfl|hn
    · exact ⟨I,h,fun A ha hd he => notMem_empty _ ((hc A).mpr ⟨ha,hd,he⟩)⟩
    obtain ⟨U,hd,hm⟩ := exists_min_image C (fun E => c.score (S \ E)) hn
    let j := c.score (S \ U)
    obtain ⟨hD,h1,h2⟩ := (hc _).mp hd
    have ls := h.extend hD (show c.score (S \ U) = j from rfl) h1 h2 (hl _ hd)
    let C' := C.filter fun E => Hits E (c.lo j)
    have hs : C' ⊂ C := by
      refine ⟨filter_subset _ _,?_⟩
      intro he
      exact missed.mpr (own (show c.score (S \ U) = j from rfl)) (mem_filter.mp (he hd)).2
    refine ih C' hs ls ?_ ?_
    · intro E
      rw [show C' = C.filter (fun E => Hits E (c.lo j)) from rfl,mem_filter,hc]
      simp only [Covers,forall_mem_insert]
      tauto
    intro E he i hi
    obtain ⟨ht,hx⟩ := mem_filter.mp he
    rcases mem_insert.mp hi with rfl|hi'
    · apply lt_of_le_of_ne (hm E ht)
      intro e
      exact missed.mpr (own e.symm) hx
    exact hl E ht i hi'

theorem chooseMarks [Fintype V] (c : Clock V) (D S : Finset V) :
    ∃ I, Final c D S I := by
  refine search (I:=∅) (C:=D.powerset.filter fun A : Finset V => #A ≤ 1) ?_ ?_ ?_
  · simp [Pick]
  · simp [Covers]
  simp

lemma Final.priority (h : Final c D S I) (h' : Final c D T J)
    (hs : S ⊆ T) (hne : I ≠ J) : First I J := by
  rcases eq_empty_or_nonempty (J \ I) with he|hn
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬I ⊆ J from fun e =>
      hne (Subset.antisymm e (sdiff_eq_empty_iff_subset.mp he)))
    exact ⟨i,hi,hi',fun j hj tj => (tj (sdiff_eq_empty_iff_subset.mp he hj)).elim⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image _ id hn
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨A,hA,hd,e⟩ := h'.1 _ hj
  obtain ⟨i,hi,hx⟩ := h.misses hA hd.1
  have hij : i ≠ j := fun e => hj' (e ▸ hi)
  have hi' : i ∉ J := fun t => missed.mpr hx (hd.2.2 i t hij)
  have hl := lt_of_le_of_ne ((h.1.list.obstruction hi hs hx).trans_eq e) hij
  exact ⟨i,hi,hi',fun k hk hk' => hl.trans_le (hm _ (mem_sdiff.mpr ⟨hk,hk'⟩))⟩

lemma Final.unique (h : Final c D S I) (h' : Final c D S J) : I = J :=
  by_contra fun e => (h.priority h' Subset.rfl e).asymm (h'.priority h Subset.rfl (Ne.symm e))

variable [Fintype V]

lemma Final.renew (h : Final c D S I) (hl : paid c S I ⊆ T)
    (hu : T ⊆ S ∪ panel c I) : Final c D T I := by
  refine ⟨?_,h.2⟩
  intro i hi
  obtain ⟨A,hA,hd,he⟩ := h.1 _ hi
  refine ⟨A,hA,hd,c.rerun he ?_ ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨hl (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hx⟩)),
      fun e => disjoint_left.mp hd.2.1 e hx⟩
  intro x hx
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  rcases mem_union.mp (hu ht) with hs|hs
  · exact (c.locate he).2 (mem_sdiff.mpr ⟨hs,hn⟩)
  exact (mem_filter.mp hs).2 _ hi

def marks (c : Clock V) (D S : Finset V) := (chooseMarks c D S).choose

lemma winner (c : Clock V) (D S : Finset V) :
    Final c D S (marks c D S) := (chooseMarks c D S).choose_spec

def ticket (c : Clock V) (D S : Finset V) : LinearExtension (Ticket V) :=
  toLinearExtension ⟨marks c D S,paid c S (marks c D S)⟩

lemma tickets_monotone (c : Clock V) (D : Finset V) : Monotone (ticket c D) := by
  intro S T h
  apply toLinearExtension.monotone
  change First (marks c D S) (marks c D T) ∨ marks c D S = marks c D T ∧
    paid c S (marks c D S) ⊆ paid c T (marks c D T)
  by_cases e : marks c D S = marks c D T
  · refine .inr ⟨e,?_⟩
    rw [e]
    exact union_subset_union Subset.rfl (sdiff_subset_sdiff h Subset.rfl)
  exact .inl ((winner c D S).priority (winner c D T) h e)

lemma ticket_eq (c : Clock V) (D T S : Finset V) :
    ticket c D T = ticket c D S ↔
      marks c D T = marks c D S ∧ paid c T (marks c D S) = paid c S (marks c D S) := by
  change (Ticket.mk (marks c D T) (paid c T (marks c D T))) =
    (Ticket.mk (marks c D S) (paid c S (marks c D S))) ↔ _
  rw [Ticket.mk.injEq]
  apply and_congr_right
  intro e
  rw [e]

theorem interval (c : Clock V) (D S T : Finset V) :
    ticket c D T = ticket c D S ↔
      paid c S (marks c D S) ⊆ T ∧ T ⊆ S ∪ panel c (marks c D S) := by
  rw [ticket_eq]
  constructor
  · rintro ⟨e,he⟩
    have h := winner c D T
    rw [e] at h
    exact (paid_iff (winner c D S).1.list h.1.list).mp he
  rintro ⟨h1,h2⟩
  exact ⟨(winner c D T).unique ((winner c D S).renew h1 h2),paid_eq h1 h2⟩

lemma allow_iff :
    S ∈ allow D K ↔ ∃ A ⊆ D, #A ≤ 1 ∧ S \ A ∈ K := by
  rw [mem_allow]
  constructor
  · rintro (hs|⟨x,_,hd,hx⟩)
    · exact ⟨∅,empty_subset _,by simp,by simpa using hs⟩
    refine ⟨{x},singleton_subset_iff.mpr hd,by simp,?_⟩
    rwa [sdiff_singleton_eq_erase]
  rintro ⟨A,hA,ha,hk⟩
  rcases eq_empty_or_nonempty A with rfl|⟨x,hx⟩
  · exact .inl (by simpa using hk)
  have he : A = {x} :=
    Subset.antisymm (fun y hy => mem_singleton.mpr (card_le_one.mp ha _ hy _ hx))
      (singleton_subset_iff.mpr hx)
  rw [he,sdiff_singleton_eq_erase] at hk
  by_cases h : x ∈ S
  · exact .inr ⟨x,h,hA hx,hk⟩
  exact .inl (by rwa [erase_eq_of_notMem h] at hk)

theorem Final.faces (h : Final c D S I) (hc : Fits c K d) :
    S ∈ allow D K ↔ ∃ i ∈ I, c.lo i ∈ K := by
  rw [allow_iff]
  constructor
  · rintro ⟨A,ha,ha',hs⟩
    obtain ⟨i,hi,hx⟩ := h.misses ha ha'
    refine ⟨i,hi,hc.closed ?_ hs⟩
    exact fun x e => mem_sdiff.mpr ⟨h.1.list.used hi e,fun a => disjoint_left.mp hx a e⟩
  rintro ⟨i,hi,hk⟩
  obtain ⟨A,ha,hd,e⟩ := h.1 _ hi
  exact ⟨A,ha,hd.1,hc.stable _ hk _ (e.trans (h.1.list.rate hi).symm)⟩

end ToleranceBundle.Permission

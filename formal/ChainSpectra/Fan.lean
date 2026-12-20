import ChainSpectra.Local

/-! A fan consists of a finite base and its permitted single-point
extensions, closed under passage to subsets. -/

open Set Topology
namespace ChainSpectra

variable {I : Type*} {K : Set (Set I)} {s B : Set I}

def fan (s B : Set I) := {t | t ⊆ s ∨ ∃ i ∈ B, t ⊆ insert i s}

theorem fan_hereditary (s B : Set I) : Hereditary (fan s B) := by
  rintro u t (hu|⟨i,hi,hu⟩) ht
  · exact .inl (ht.trans hu)
  · exact .inr ⟨i,hi,ht.trans hu⟩

theorem fan_subset (hk : Hereditary K) (hs : s ∈ K) (hB : B ⊆ extensions K s) :
    fan s B ⊆ K := by
  rintro t (ht|⟨i,hi,ht⟩)
  · exact hk hs ht
  · exact hk (hB hi).2 ht

theorem fan_outside {x : Set I} (hx : x ∈ fan s B)
    {i : I} (hi : i ∈ x) (his : i ∉ s) : i ∈ B ∧ x ⊆ insert i s := by
  rcases hx with h|⟨j,hj,h⟩
  · exact (his (h hi)).elim
  have he : i = j := (mem_insert_iff.mp (h hi)).resolve_right his
  subst j
  exact ⟨hj,h⟩

theorem fan_derived_subset (hs : s.Finite) {x : Set I}
    (hx : x ∈ derivedSet (fan s B)) : x ⊆ s := by
  intro i hi
  by_contra his
  have hsub : x ⊆ insert i s := by
    intro j hj
    obtain ⟨y,hy,_,ha⟩ := derived_cube.mp hx _ ((finite_singleton i).insert j)
    have hi' : i ∈ y := (ha i (Or.inr rfl)).mp hi
    exact (fan_outside hy hi' his).2 ((ha j (Or.inl rfl)).mp hj)
  obtain ⟨y,hy,hne,ha⟩ := derived_cube.mp hx _ (hs.insert i)
  have hy' := (fan_outside hy ((ha i (Or.inl rfl)).mp hi) his).2
  apply hne
  exact Subset.antisymm (fun j h => (ha j (hy' h)).mpr h)
    (fun j h => (ha j (hsub h)).mp h)

theorem fan_closed (hs : s.Finite) (B : Set I) : IsClosed (fan s B) :=
  (isClosed_iff_derivedSet_subset _).mpr fun _ h => .inl (fan_derived_subset hs h)

theorem fan_derived (hs : s.Finite) (hB : B.Infinite) (hdis : ∀ i ∈ B, i ∉ s) :
    s ∈ derivedSet (fan s B) := by
  rw [finite_derived_iff (fan_hereditary _ _) hs]
  exact hB.mono fun i hi => ⟨hdis i hi,.inr ⟨i,hi,Subset.rfl⟩⟩

end ChainSpectra

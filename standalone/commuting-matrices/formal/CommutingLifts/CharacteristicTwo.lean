module
public import CommutingLifts.Adjoin
public import CommutingLifts.Twisted

/-!
# Simultaneous lifting in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K R I : Type*} [Field K] [CommRing R] {f : R →+* K}

namespace Adjoin

def Entries (P : K → Prop) (A : Triple I K) : Prop :=
  (∀ i j, P (A.1 i j)) ∧ (∀ i j, P (A.2.1 i j)) ∧ (∀ i j, P (A.2.2 i j))

omit [Field K] in
lemma Entries.map {T : Type*} {P : K → Prop} {Q : T → Prop}
    {A : Triple I K} (h : Entries P A) (g : K → T) (hg : ∀ z, P z → Q (g z)) :
    Entries Q (project g A) :=
  ⟨fun i j => hg _ (h.1 i j),fun i j => hg _ (h.2.1 i j),fun i j => hg _ (h.2.2 i j)⟩


variable [Fintype I] [CharP K 2]

/-- A finite list of possible nonsquares suffices. A quadratic extension
decreases the length of this list without any global perfection step. -/
theorem lift_pending (n : ℕ) (hf : Thickening f) {A : Triple I K} (hA : IsCommuting A)
    (s : List K) (hn : s.length = n) (hs : Entries (Pending s) A) : HasLift f A := by
  induction n generalizing R K with
  | zero =>
    have h : s = [] := List.length_eq_zero_iff.mp hn
    apply hf.lift_of_squares hA
    simpa [Entries,Pending,h,AllSquares] using hs
  | succ n ih =>
    cases s with
    | nil => simp at hn
    | cons x s =>
      have he : s.length = n := Nat.succ.inj hn
      by_cases hx : IsSquare x
      · apply ih hf hA s he
        have hh (z : K) (h : Pending (x::s) z) : Pending s z := by
          rcases h with h|h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl|hz
            · exact Or.inl hx
            · exact Or.inr hz
        exact ⟨fun i j => hh _ (hs.1 i j),fun i j => hh _ (hs.2.1 i j),
          fun i j => hh _ (hs.2.2 i j)⟩
      · obtain ⟨a,rfl⟩ := hf.onto x
        have fact : Fact (¬ IsSquare (f a)) := ⟨hx⟩
        have char : CharP (Root (f a)) 2 :=
          charP_of_injective_ringHom (f := includeRoot (f a))
            QuadraticAlgebra.algebraMap_injective 2
        apply descend hf a
        exact ih (extension hf a) (project_commuting (includeRoot (f a)) hA)
          (s.map (includeRoot (f a))) (by rw [List.length_map,he])
          (hs.map _ (remove_head _ _))

end Adjoin

variable [Fintype I] [CharP K 2]

/-- Simultaneous lifting of any commuting triple over any field of
characteristic two, through any commutative square-zero thickening. -/
theorem lift_three (hf : Thickening f) {A : Triple I K} (hA : IsCommuting A) : HasLift f A := by
  let entries := fun (M : Matrix I I K) =>
    (Finset.univ : Finset (I × I)).toList.map (fun p => M p.1 p.2)
  have hm (M : Matrix I I K) (i j : I) : M i j ∈ entries M :=
    List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  apply Adjoin.lift_pending _ hf hA (entries A.1 ++ entries A.2.1 ++ entries A.2.2) rfl
  exact ⟨fun i j => Or.inr (List.mem_append_left _ (List.mem_append_left _ (hm _ i j))),
    fun i j => Or.inr (List.mem_append_left _ (List.mem_append_right _ (hm _ i j))),
    fun i j => Or.inr (List.mem_append_right _ (hm _ i j))⟩

end
end CommutingLifts

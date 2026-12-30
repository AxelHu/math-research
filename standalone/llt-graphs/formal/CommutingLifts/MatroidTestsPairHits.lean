module
public import CommutingLifts.MatroidTestsPairsAt
public import CommutingLifts.MatroidTestsRookFlags

/-!
# Exactly which labelled pairs can change under each toggle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Toggles Cube Cube.Vertex

namespace PairsAt
open Rooks Collisions

variable {n s : ℕ} {I : Type} [Fintype I] {o : OrderCode s}
    (L : PairsAt o I) (f : Fin n → I)
    (e : Bridge.Edge (Fin (s+1)))

theorem hits (u : Vertex n) (v w : Pieces s I) :
    (L.strip f u).meets o e v w ↔
      ∃ i, v = .inr (i,false) ∧ w = .inr (i,true) ∧ live f u i ∧ L.edge i = key o e := by
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      refine iff_of_false (fun h => ?_) (by simp)
      have h' : a = b := o.injective (Fin.ext h.1)
      subst b
      exact (by simp [before] : ¬(L.strip f u).before o (.inl a) (.inl a)) h.2.1
    | inr b =>
      exact iff_of_false (fun h => (separated (fillers o (Function.Embedding.refl _))
        (L.core f u) a b).ne h.1) (by simp)
  | inr a =>
    cases w with
    | inl b =>
      exact iff_of_false (fun h => (separated (fillers o (Function.Embedding.refl _))
        (L.core f u) b a).ne' h.1) (by simp)
    | inr b =>
      rcases a with ⟨a,c⟩
      rcases b with ⟨b,h⟩
      have he : ((L.strip f u).level (.inr (a,c)) = (L.strip f u).level (.inr (b,h)) ∧
          (L.strip f u).before o (.inr (a,c)) (.inr (b,h))) ↔
          a = b ∧ c = false ∧ h = true ∧ live f u a := by
        change (_ + (L.core f u).level (a,c) = _ + (L.core f u).level (b,h) ∧
          (L.core f u).before o (a,c) (b,h)) ↔ _
        rw [Nat.add_left_cancel_iff]
        exact L.arrow f u a b c h
      rw [Rooks.meets,← and_assoc,he]
      constructor
      · rintro ⟨⟨rfl,rfl,rfl,hl⟩,hk⟩
        exact ⟨a,rfl,rfl,hl,hk⟩
      · rintro ⟨i,h₁,h₂,hl,hk⟩
        cases h₁
        cases h₂
        exact ⟨⟨rfl,rfl,rfl,hl⟩,hk⟩

theorem less {u v : Vertex n} {j : Fin n} (h : Cube.Edge j u v) :
    ∀ a b, (L.strip f v).meets o e a b → (L.strip f u).meets o e a b := by
  intro a b hm
  obtain ⟨i,rfl,rfl,hl,he⟩ := (L.hits f e v a b).mp hm
  exact (L.hits f e u _ _).mpr ⟨i,rfl,rfl,
    fun k hk => ((disabled h).mp (hl k hk)).1, he⟩

theorem same {u v : Vertex n} {j : Fin n} (h : Cube.Edge j u v)
    (hn : L.edge (f j) ≠ key o e) :
    ∀ a b, (L.strip f u).meets o e a b → (L.strip f v).meets o e a b := by
  intro a b hm
  obtain ⟨i,rfl,rfl,hl,he⟩ := (L.hits f e u a b).mp hm
  refine (L.hits f e v _ _).mpr ⟨i,rfl,rfl,?_,he⟩
  intro k hk
  exact (disabled h).mpr ⟨hl k hk,fun hkj => hn (by rw [← hkj,hk,he])⟩

end PairsAt

end MatroidTests

end
end CommutingLifts

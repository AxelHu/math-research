module
public import CommutingLifts.CollisionsForestComponents
public import CommutingLifts.CumulantsFusion

/-!
# Compressing disconnected components to a tree and detecting a change on every long chain
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ChainWeight
open Finset
open scoped Classical
namespace Forest
variable {s n t m : ℕ}


/-- Fusing colors in two different components preserves independence. -/
theorem fuse {E : Edges (s+1) n} (h : Independent E)
    {π : Restrictions.Part (s+1)} (hp : Inside E π) {a b : Clr (s+1)}
    (hab : ¬π a b) (F : Fusion a b) : Independent (moveAlong E F.q) := by
  intro ρ hr
  let σ := Setoid.comap F.q ρ
  have ht : π ⊓ σ < σ := lt_of_le_not_ge inf_le_right (by
    intro hle
    have hσ : σ a b := show ρ (F.q a) (F.q b) from F.eq ▸ ρ.refl _
    exact hab (hle hσ).1)
  have hb : blocks σ = blocks ρ := blocks_comap (fun i => ⟨_,F.section_q i⟩) _
  have hh : Inside E (π ⊓ σ) := fun i => ⟨hp i,hr i⟩
  have := block_drop _ _ ht
  have := h _ hh
  omega

/-- A forest with n edges can be made into a tree on n+1 colors
by identifying colors only across different components. -/
theorem compress {E : Edges s n} (h : Independent E) :
    ∃ q : Clr s → Clr n, Function.Surjective q ∧ Independent (moveAlong E q) := by
  induction s with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h.bound
    subst n
    exact ⟨id,Function.surjective_id,h⟩
  | succ s ih =>
    rcases h.bound.eq_or_lt with hn|hn
    · subst n
      exact ⟨id,Function.surjective_id,h⟩
    obtain ⟨π,hp,a,b,hab⟩ := disconnected E hn
    obtain ⟨F⟩ := Fusion.available (show a ≠ b by rintro rfl; exact hab (π.refl _))
    obtain ⟨q,hq,ht⟩ := ih (fuse h hp hab F)
    exact ⟨q ∘ F.q,hq.comp (fun i => ⟨_,F.section_q i⟩),ht⟩

theorem spanning {E : Edges n n} (h : Independent E) {π : Part n} (hp : Inside E π) : π = ⊤ := by
  by_contra hn
  have := many_blocks hn
  have := h _ hp
  omega

theorem short {E : Edges s n} (h : Independent E) (l : Chains.Cell (Part s) (m+1))
    (hp : Inside E (l.val.headD ⊤)) : m+n ≤ s := by
  have hb := length_bound l.val l.property.2.1 (blocks (l.val.headD ⊤)) (by
    intro π hπ
    rcases (l.property.start_le π hπ).eq_or_lt with h|h
    · exact (congrArg blocks h).symm.le
    · exact (block_drop _ _ h).le)
  rw [l.property.1] at hb
  have := h _ hp
  omega

theorem exposed {E : Edges s n} (h : Independent E) (l : Chains.Cell (Part s) (m+1))
    (hm : s < m+n) : ∃ i, ¬(l.val.headD ⊤) (E i).1 (E i).2 :=
  not_forall.mp (fun h' => hm.not_ge (short h l h'))

end Forest

end Collisions

end
end CommutingLifts

module
public import CommutingLifts.CollisionsForest

/-!
# Full rank is equivalent to the elementary component count, including isolated colors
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


/-- The partition into components is the finest partition containing
the edges, computed by one merger per edge. -/
theorem components (E : Edges s n) :
    ∃ π, Inside E π ∧ s+1 ≤ blocks π + n ∧ ∀ σ, Inside E σ → π ≤ σ := by
  induction n with
  | zero =>
    exact ⟨⊥,fun i => Fin.elim0 i,by rw [bot_blocks,add_zero],fun _ _ => bot_le⟩
  | succ n ih =>
    obtain ⟨π,hp,hb,hi⟩ := ih (tail E)
    let a := (E 0).1
    let b := (E 0).2
    refine ⟨glue π a b,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact self_glue _ a b
      | succ j => exact refine_glue _ _ _ (hp j)
    · have := glue_count π a b
      omega
    · intro σ hs
      have hu := hi σ fun i => hs i.succ
      have he : σ a b := hs 0
      intro i j h
      rw [glue,Setoid.ker_def] at h
      split_ifs at h with hx hy hy
      · exact hu (π.trans hx (π.symm hy))
      · exact σ.trans (σ.trans (hu hx) he) (hu (key_eq.mp h))
      · exact σ.trans (hu (key_eq.mp h)) (σ.symm (σ.trans (hu hy) he))
      · exact hu (key_eq.mp h)

theorem independent_iff {E : Edges s n} {π : Part s} (hp : Inside E π)
    (hi : ∀ σ, Inside E σ → π ≤ σ) : Independent E ↔ blocks π + n = s + 1 := by
  constructor
  · intro h
    obtain ⟨σ,hs,hb,hm⟩ := components E
    rw [← le_antisymm (hm π hp) (hi σ hs)]
    exact le_antisymm (h _ hs) hb
  · intro h σ hs
    rcases (hi σ hs).eq_or_lt with rfl|h₁
    · exact h.le
    · have := block_drop _ _ h₁
      omega

theorem blocks_comap {q : Clr s → Clr t} (hs : Function.Surjective q) (η : Part t) :
    blocks (Setoid.comap q η) = blocks η := by
  let f : Quotient (Setoid.comap q η) → Quotient η := Quotient.map q (fun _ _ h => h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
      exact fun he => Quotient.sound (show η (q x) (q y) from Quotient.exact he)
    · intro a
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨Quotient.mk _ x,rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective f hf)

variable {E : Edges s n}

theorem disconnected (E : Edges s n) (hn : n < s) :
    ∃ π, Inside E π ∧ ∃ a b, ¬ π a b := by
  obtain ⟨π,hp,hb,_⟩ := components E
  refine ⟨π,hp,?_⟩
  by_contra! he
  have ht : π = ⊤ := top_le_iff.mp (fun {_ _} _ => he _ _)
  rw [ht,one_block] at hb
  omega

end Forest

end Collisions

end
end CommutingLifts

module
public import CommutingLifts.CumulantsPacking

/-!
# Building the alternating forest on the actual box variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset
open scoped Classical

variable [Fintype V]

def group : Finset (Perm V) := univ.filter fun τ => ∀ u, g.col (τ u) = g.col u

theorem identity : (1 : Perm V) ∈ g.group := by simp [group]

theorem member (τ : Perm V) : τ ∈ g.group ↔ ∀ u, g.col (τ u) = g.col u := by
  simp only [group, mem_filter, mem_univ, true_and]

theorem closed {u v : V} (h : g.col u = g.col v) (τ : Perm V) (ht : τ ∈ g.group) :
    τ * swap u v ∈ g.group := by
  rw [g.member] at ht ⊢
  intro a
  rw [Perm.mul_apply, ht]
  by_cases ha : a = u
  · rw [ha, swap_apply_left, h]
  by_cases hb : a = v
  · rwa [hb, swap_apply_right]
  rw [swap_apply_of_ne_of_ne ha hb]

namespace Packing

variable {g} {p : Pairs C} {d : V → V → Prop} (P : g.Packing p d)

def par : V → V := Function.extend P.src P.dst id

omit [Fintype V] in
theorem parent (e) : P.par (P.src e) = P.dst e :=
  P.distinct.extend_apply _ _ _

def forest : Paths.Forest V where
  par := P.par
  rank v := #{u | v < u}
  drop v h := by
    have lt : v < P.par v := by
      by_cases hv : ∃ e, P.src e = v
      · obtain ⟨e,rfl⟩ := hv
        rw [P.parent]
        exact g.earlier (P.step e).1.1
      · exact (h (Function.extend_apply' _ _ _ hv)).elim
    apply Finset.card_lt_card
    rw [Finset.ssubset_def]
    constructor
    · intro u hu
      simp only [mem_filter,mem_univ,true_and] at hu ⊢
      exact lt.trans hu
    · intro hs
      have := hs (show P.par v ∈ Finset.univ.filter (v < ·) by simp [lt])
      simp at this

theorem link (e) : P.forest.par (P.src e) = P.dst e := P.parent e

theorem triple (i) : P.forest.par (P.src (i,true)) = P.src (i,false) := P.link _

theorem different (e) : P.forest.par (P.src e) ≠ P.src e := by
  rw [P.link]
  exact (g.earlier (P.step e).1.1).ne'

theorem swap_closed (i) (τ : Perm V) (ht : τ ∈ g.group) :
    τ * swap (P.src (i,true)) (P.forest.par (P.src (i,false))) ∈ g.group := by
  rw [P.link]
  exact g.closed (g.two (P.ab i) (P.bc i)).1 τ ht

end Packing
end Grid

end Cumulants

end
end CommutingLifts

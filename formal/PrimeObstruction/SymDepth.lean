import PrimeObstruction.SymWeight

/-!
# Repeating the average at one rank

Use the common source filtration for the lower ranks. Its image may
be smaller than the intersection of the merger kernels in the target,
which suffices because we begin with differences in the source.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Finset
open CayleyGame (derived)
open scoped commutatorElement

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def level (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq Y] (r : ℕ) :
    Finset (X ⊕ Y → Y) := by
  classical
  exact univ.filter (fun p => Good p ∧ rank p = r)

lemma mem_level {r : ℕ} {p : X ⊕ Y → Y} :
    p ∈ level X Y r ↔ Good p ∧ rank p = r := by
  classical
  simp [level]

variable {r : ℕ} {b : X} {w : FreeGroup (X ⊕ Y)}

lemma lower_iff : Invariant b (lower X Y r) w ↔
    ∀ p : X ⊕ Y → Y, Good p → rank p < r → Invariant b (kernel p) w := by
  constructor
  · exact fun h p hp hr => h.mono (iInf_le_of_le p (iInf_le _ ⟨hp, hr⟩))
  intro h g
  apply QuotientGroup.eq.mpr
  simp only [lower, Subgroup.mem_iInf]
  exact fun p he => QuotientGroup.eq.mp (h p he.1 he.2 g)

variable [DecidableEq X] [Fintype (Fix b)]

lemma sweep (U : Subgroup (FreeGroup (X ⊕ Y))) [U.Normal]
    (hw : Weight b w) (hl : Invariant b (lower X Y r) w)
    (h : ∀ p ∈ level X Y r, Invariant b (U ⊔ kernel p) w)
    (s : Finset (X ⊕ Y → Y)) (hs : s ⊆ level X Y r) :
    ∃ v : FreeGroup (X ⊕ Y), Weight b v ∧ Invariant b (lower X Y r) v ∧
      (∀ p ∈ level X Y r, Invariant b (U ⊔ kernel p) v) ∧
      ∀ p ∈ s, Invariant b (⁅U,U⁆ ⊔ kernel p) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, hl, h, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨hv, hi⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨τ, hτ⟩ := (mem_level.mp hv).1
    obtain ⟨v, hwt, hl', hp, hq⟩ := ih hi
    refine ⟨average b τ v, hwt.average τ, hl'.average τ, fun q hqp => (hp q hqp).average τ, ?_⟩
    intro q hqp
    rcases Finset.mem_insert.mp hqp with rfl | hqs
    · exact advance hτ (hp q hv)
    exact (hq q hqs).average τ

theorem deepen (hw : Weight b w) (hl : Invariant b (lower X Y r) w) (d : ℕ) :
    ∃ v : FreeGroup (X ⊕ Y), Weight b v ∧ Invariant b (lower X Y r) v ∧
      ∀ p ∈ level X Y r, Invariant b (derived (lower X Y r) d ⊔ kernel p) v := by
  induction d with
  | zero => exact ⟨w, hw, hl, fun _ _ => hl.mono le_sup_left⟩
  | succ d ih =>
    obtain ⟨v, hv, hl', hi⟩ := ih
    obtain ⟨u, hu, hl'', _, he⟩ := sweep _ hv hl' hi _ (Finset.Subset.refl _)
    exact ⟨u, hu, hl'', he⟩

end PrimeObstruction.Symmetric

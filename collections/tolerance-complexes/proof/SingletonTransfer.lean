import SingletonClock
import GraphBound
import ToleranceTrees.Sharp
import ToleranceClocks.Colour

/-! Weighted tolerance and the colourful conclusion at a singleton pivot. -/
noncomputable section
namespace ToleranceBundle
open Finset ToleranceTrees ToleranceClocks
open scoped Classical

variable {V : Type} [DecidableEq V] {K : Family V}

lemma relax {d D : ℕ} (h : Collapses d K) (le : d ≤ D) : Collapses D K := by
  induction h with
  | empty => exact .empty
  | step hs hf _ ih => exact .step (hs.trans le) hf ih

/-- The matching lower bound also follows from the sharp two-bag example
and the presentation theorem, without assuming a numerical value for η. -/
theorem eta_graph (t : ℕ) : eta 2 (t+1) = 2*t+2 := by
  have hi := graph_bound t
  obtain ⟨P,hk,hc,hn⟩ := ToleranceTrees.sharp t
  have ht : Collapses (eta 2 (t+1) - 1) (tolerance t P) :=
    full_collapse (one_clock hk hc) t
  have lo : ¬ eta 2 (t+1) - 1 ≤ 2*t := fun h => hn (relax ht h)
  omega

variable [Fintype V]

theorem weighted_one (hk : Closed K) (hc : Collapses 1 K) (w : V → ℕ) (t : ℕ) :
    Presented (weighted w t K) (2*t+1) := by
  have ht : Presented (weighted w t K) (eta 2 (t+1) - 1) :=
    weighted_transfer (one_clock hk hc) w t
  rw [eta_graph] at ht
  exact ht

theorem collapse_one (hk : Closed K) (hc : Collapses 1 K) (w : V → ℕ) (t : ℕ) :
    Collapses (2*t+1) (weighted w t K) :=
  collapse (weighted_one hk hc w t)

theorem unit_one (hk : Closed K) (hc : Collapses 1 K) (t : ℕ) :
    Presented (tolerance t K) (2*t+1) := by
  have ht : Presented (tolerance t K) (eta 2 (t+1) - 1) := transfer (one_clock hk hc) t
  rw [eta_graph] at ht
  exact ht

theorem colourful_one {I : Type} [DecidableEq I] (hk : Closed K) (hc : Collapses 1 K)
    (w : V → ℕ) (t : ℕ) (χ : V → I)
    (test : ∀ S, rainbow χ S → #S ≤ 2*t+2 → S ∈ weighted w t K) :
    ∃ C : Finset I, #C ≤ 2*t+1 ∧ {x ∈ (univ : Finset V) | χ x ∉ C} ∈ weighted w t K :=
  colour (weighted_one hk hc w t) χ test

end ToleranceBundle

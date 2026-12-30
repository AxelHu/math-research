module

public import FourAnalysis.MartonInverse

@[expose] public section

/-!
# Interface to the formal bounded-torsion covering theorem

The set-valued statement below is the signature of the public
torsion_PFR theorem. Neither this adapter nor the inverse modules
require importing the entropy development.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical Pointwise

/-- The set version with the numerical constants from PFR.TorsionEndgame. -/
def SetCover (G : Type*) [AddCommGroup G] (m : ℕ) : Prop :=
  ∀ {A : Set G}, A.Finite → ∀ {K : ℝ}, A.Nonempty → (Nat.card (A+A) : ℝ) ≤ K * A.ncard →
    ∃ (H : AddSubgroup G) (c : Set G), c.Finite ∧ (H : Set G).Finite ∧
      Nat.card c < m * K ^ (256 * m ^ 3 + 1) ∧ (H : Set G).ncard ≤ A.ncard ∧ A ⊆ c + H

def coverCost (m : ℕ) : ℕ := 256 * m ^ 3 + 1

private lemma prefactor {m : ℕ} :
    (m : ℝ) ≤ 2 ^ coverCost m := by
  have h : m ≤ coverCost m := by
    unfold coverCost
    have hm := Nat.le_self_pow (show 3 ≠ 0 by decide) m
    omega
  exact_mod_cast (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h))

theorem SetCover.covering {G : Type*} [AddCommGroup G] {m : ℕ}
    (h : SetCover G m) : Covering G (coverCost m) := by
  intro B K hn hk hd
  have hcard : (Nat.card ((B : Set G)+(B : Set G)) : ℝ) ≤ K * (B : Set G).ncard := by
    rw [Nat.card_coe_set_eq, ← coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hd
  obtain ⟨H,U,hU,-,hu,hH,hs⟩ := h B.finite_toSet (coe_nonempty.mpr hn) hcard
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hH
  refine ⟨H, hU.toFinset, hH, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card U hU, ← Nat.card_coe_set_eq, mul_pow]
    exact hu.le.trans (mul_le_mul_of_nonneg_right prefactor
      (pow_nonneg (by linarith : 0 ≤ K) _))
  · intro y hy
    obtain ⟨u,hu',v,hv,rfl⟩ := Set.mem_add.mp (hs hy)
    exact ⟨u, hU.mem_toFinset.mpr hu', by rwa [add_sub_cancel_left]⟩

end
end FourAnalysis.Inversion

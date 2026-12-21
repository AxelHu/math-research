import CutOverlaps.RungWeights

/-! When s is excluded on the interval from k minus
a remote length to k plus a fixed width, the residual
column cost at k is exponentially small. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

def expand (B l : ℕ) (E : Finset ℕ) :=
  E.biUnion fun k => Finset.Icc (k-l) (k+B)

theorem expand_card (B l : ℕ) (E : Finset ℕ) :
    (expand B l E).card ≤ E.card * (l+B+1) := by
  refine card_biUnion_le.trans ?_
  have h : ∑ _ ∈ E, (l+B+1) = E.card * (l+B+1) := by
    rw [sum_const,smul_eq_mul]
  refine le_trans ?_ h.le
  refine sum_le_sum fun k _ => ?_
  rw [Nat.card_Icc]
  omega

theorem remote {E S : Finset ℕ} {k : ℕ} (B l : ℕ)
    (far : ∀ s ∈ S, s ∉ expand B l E) (hk : k ∈ E) :
    ∑ s ∈ S, cap B s k ≤ (2:ℝ)⁻¹ ^ l := by
  have h (s) (hs : s ∈ S) (le : s ≤ k+B) : s < k-l := by
    by_contra! old
    exact far s hs (mem_biUnion.mpr ⟨k,hk,mem_Icc.mpr ⟨old,le⟩⟩)
  by_cases full : l ≤ k
  · refine le_trans ?_ ((bill S (k-l) k).trans_eq ?_)
    · refine sum_le_sum fun s hs => ?_
      unfold cap
      split
      · rename_i le
        rw [if_pos (h s hs le)]
      split <;> [exact (positive _ _).le;exact le_rfl]
    rw [ratio,inv_pow,div_eq_iff (by positivity)]
    have fac : (2:ℝ)^k = 2^l*2^(k-l) := by rw [←pow_add,Nat.add_sub_of_le full]
    field_simp
    linarith only [fac]
  have no (s) (hs : s ∈ S) : ¬ s ≤ k+B := fun le => by have := h s hs le; omega
  unfold cap
  rw [sum_eq_zero (fun s hs => if_neg (no s hs))]
  positivity

end CutOverlaps.Dictionary.Transfer

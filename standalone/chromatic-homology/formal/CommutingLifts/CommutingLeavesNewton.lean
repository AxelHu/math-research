module
public import CommutingLifts.CommutingLeavesTraceBlocks

/-!
# Finite inversion of the padded trace counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Reconstruction

variable {V Ω : Type*} (G : SimpleGraph V) (x : V) (col : Ω → V)

def transform (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (n+1), n.choose i * a i

theorem transform_step (a : ℕ → ℕ) (n : ℕ) :
    transform a (n+1) = transform a n + transform (fun k => a (k+1)) n := by
  unfold transform
  rw [sum_range_succ', sum_range_succ' (f := fun i => n.choose i * a i)]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
  have e : (∑ i ∈ range (n+1), n.choose (i+1) * a (i+1)) =
      ∑ i ∈ range n, n.choose (i+1) * a (i+1) := by
    rw [sum_range_succ]
    simp
  rw [e]
  omega

def diff (u : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => u
  | k+1 => fun n => diff u k (n+1) - diff u k n

theorem diff_transform (a : ℕ → ℕ) (s n : ℕ) :
    diff (transform a) s n = transform (fun k => a (s+k)) n := by
  induction s generalizing n with
  | zero => simp [diff]
  | succ s ih =>
    simp only [diff, ih]
    rw [transform_step, Nat.add_sub_cancel_left]
    simp only [Nat.succ_add, Nat.add_succ]

theorem diff_local {f g : ℕ → ℕ} {s n : ℕ} (he : ∀ i ≤ n+s, f i = g i) :
    diff f s n = diff g s n := by
  induction s generalizing n with
  | zero => exact he n le_rfl
  | succ s ih =>
    simp only [diff]
    rw [ih (n := n+1) (fun i hi => he i (by omega)), ih (n := n) (fun i hi => he i (by omega))]

/-- n unmarked positions, the separate distinguished slot is nonempty.
Choose positions carrying nonempty traces, then the ordered compressed list. -/
abbrev Padded (w : Ω) (n : ℕ) :=
  Σ s : Fin (n+1), (↥((range n).powersetCard s.val)) ×
    Quotient (sameTraces G x col w s.val)

def axis (w : Ω) (n : ℕ) := Nat.card (Padded G x col w n)

def score (n : ℕ) (u : ℕ → ℕ) : ℕ :=
  (range n).sup fun s => if 0 < diff u s 0 then s+1 else 0

variable {G x col} [Fintype Ω] {w : Ω}

theorem padded_count :
    axis G x col w = transform (count G x col w) := by
  funext n
  rw [axis, Padded, Nat.card_sigma, transform, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro s _
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, card_range]
  rfl

theorem finite_coefficients {u : ℕ → ℕ} {s : ℕ} (he : ∀ i ≤ s, u i = axis G x col w i) :
    diff u s 0 = count G x col w s := by
  rw [diff_local (g := axis G x col w) (fun i hi => he i (by omega)), padded_count,
    diff_transform]
  simp [transform]

theorem recover_degree (hg : G.Connected) (hc : Covers x col) {n : ℕ}
    (hn : Fintype.card Ω ≤ n) {u : ℕ → ℕ}
    (he : ∀ i < n, u i = axis G x col w i) :
    score n u = Fintype.card (Anchor G x col) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rw [finite_coefficients (s := s) (fun i hi => he i (by rw [mem_range] at hs; omega))]
    split
    next hp => exact block_bound hp
    next => exact Nat.zero_le _
  · cases h : Fintype.card (Anchor G x col) with
    | zero => exact Nat.zero_le _
    | succ s =>
      have hw : Fintype.card (Anchor G x col) ≤ Fintype.card Ω :=
        Fintype.card_subtype_le _
      have hs : s ∈ range n := mem_range.mpr (by omega)
      have hd := finite_coefficients (s := s) (fun i hi => he i (by omega))
      have hp : 0 < diff u s 0 := hd.symm ▸ block_attained (w := w) hg hc h
      unfold score
      have le := Finset.le_sup (f := fun k => if 0 < diff u k 0 then k+1 else 0) hs
      rwa [ite_eq_left hp] at le

end Reconstruction

end CommutingLeaves

end
end CommutingLifts

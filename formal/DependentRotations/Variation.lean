import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quadratic variation on a finite ordered index set. All bounds are in
squared units. Weak partitions are allowed in the intermediate lemmas
so that a short chain can be padded with copies of its endpoint.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E]

def energy (x : ℕ → E) (m : ℕ) : ℝ :=
  ‖x 0‖ ^ 2 + ∑ j ∈ range m, ‖x (j+1) - x j‖ ^ 2

def VariationLE (N : ℕ) (x : ℕ → E) (B : ℝ) : Prop :=
  ∀ (m : ℕ) (t : ℕ → ℕ), t 0 = 0 → Monotone t → t m ≤ N → energy (x ∘ t) m ≤ B

theorem energy_succ (x : ℕ → E) (m : ℕ) :
    energy x (m+1) = energy x m + ‖x (m+1) - x m‖^2 := by
  unfold energy
  rw [sum_range_succ, add_assoc]

theorem energy_agree {x y : ℕ → E} {m : ℕ} (h : ∀ j ≤ m, x j = y j) :
    energy x m = energy y m := by
  unfold energy
  rw [h 0 (Nat.zero_le m)]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have hlt := mem_range.mp hj
  rw [h j hlt.le, h (j+1) hlt]

theorem energy_mono (x : ℕ → E) {m n : ℕ} (h : m ≤ n) :
    energy x m ≤ energy x n := by
  unfold energy
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; positivity)

theorem sum_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m), f i =
      ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ _ (2*m+1), sum_range_succ _ (2*m),
      sum_range_succ _ m, ih, add_assoc]

private theorem extend_strict {u : ℕ → ℕ} (hinc : StrictMono u) {k n : ℕ}
    (h : u k < n) :
    ∃ v : ℕ → ℕ, (∀ j ≤ k, v j = u j) ∧ v (k+1) = n ∧ StrictMono v := by
  let v : ℕ → ℕ := fun j => if j ≤ k then u j else n + (j-(k+1))
  refine ⟨v, fun j hj => if_pos hj, by simp [v], ?_⟩
  intro i j hij
  simp only [v]
  split_ifs with hi hj hj
  · exact hinc hij
  · have hle := hinc.monotone hi
    omega
  · omega
  · omega

theorem compress (x : ℕ → E) (t : ℕ → ℕ) (ht : t 0 = 0) (hm : Monotone t)
    (m : ℕ) :
    ∃ (k : ℕ) (u : ℕ → ℕ), u 0 = 0 ∧ StrictMono u ∧ u k = t m ∧
      k ≤ t m ∧ energy (x ∘ u) k = energy (x ∘ t) m := by
  induction m with
  | zero =>
    refine ⟨0, id, rfl, strictMono_id, ht.symm, Nat.zero_le _, ?_⟩
    simp [energy, ht]
  | succ m ih =>
    obtain ⟨k, u, hu, hinc, hk, hkm, hen⟩ := ih
    rw [energy_succ (x ∘ t) m]
    rcases (hm (Nat.le_succ m)).eq_or_lt with heq|hlt
    · refine ⟨k,u,hu,hinc,hk.trans heq, hkm.trans heq.le, ?_⟩
      simp [Function.comp_apply, ← heq, hen]
    · obtain ⟨v, huv, hlast, hv⟩ := extend_strict hinc (hk.trans_lt hlt)
      refine ⟨k+1,v,(huv 0 (Nat.zero_le _)).trans hu,hv,hlast,Nat.succ_le_of_lt (hkm.trans_lt hlt),?_⟩
      have hsame : energy (x ∘ v) k = energy (x ∘ u) k :=
        energy_agree (fun j hj => congrArg x (huv j hj))
      rw [energy_succ, hsame, hen]
      simp only [Function.comp_apply, hlast, huv k le_rfl, hk]

theorem variationLE_iff {N : ℕ} {x : ℕ → E} {B : ℝ} :
    VariationLE N x B ↔ ∀ (m : ℕ) (t : ℕ → ℕ),
      t 0 = 0 → StrictMono t → t m = N → energy (x ∘ t) m ≤ B := by
  constructor
  · intro h m t hz ht hN
    exact h m t hz ht.monotone hN.le
  · intro h m t hz ht hN
    obtain ⟨k,u,hu,hinc,hk,_,he⟩ := compress x t hz ht m
    rw [← he]
    rcases hN.eq_or_lt with heq|hlt
    · exact h k u hu hinc (hk.trans heq)
    obtain ⟨v, huv, hlast, hv⟩ := extend_strict hinc (hk.trans_lt hlt)
    have hsame : energy (x ∘ v) k = energy (x ∘ u) k :=
      energy_agree (fun j hj => congrArg x (huv j hj))
    rw [← hsame]
    exact (energy_mono _ (Nat.le_succ k)).trans
      (h (k+1) v ((huv 0 (Nat.zero_le _)).trans hu) hv hlast)

theorem VariationLE.nonneg {N : ℕ} {x : ℕ → E} {B : ℝ} (h : VariationLE N x B) :
    0 ≤ B := by
  have h0 := h 0 id rfl monotone_id (Nat.zero_le _)
  exact le_trans (by unfold energy; positivity) h0

end DependentRotations

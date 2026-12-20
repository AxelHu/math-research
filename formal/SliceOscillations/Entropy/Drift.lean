import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Follow the lag-k chains separately. Reset before the accumulated
length reaches the tolerance. We record the cost of a reset by one. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Drift

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

variable {Q : Type*} [PseudoMetricSpace Q]

def carry (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  if _h : k+1 ≤ i then
    let r := carry u k δ (i-(k+1)) + dist (u (i-(k+1))) (u i)
    if r < δ then r else 0
  else 0
termination_by i

def cost (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  if k+1 ≤ i ∧ carry u k δ (i-(k+1)) + dist (u (i-(k+1))) (u i) < δ
  then 0 else 1

variable {u : ℕ → Q} {k i : ℕ} {δ : ℝ}

theorem initial (u : ℕ → Q) (δ : ℝ) (h : i < k+1) :
    carry u k δ i = 0 ∧ cost u k δ i = 1 := by
  rw [carry,dif_neg h.not_ge,cost,if_neg (fun b => h.not_ge b.1)]
  exact ⟨rfl,rfl⟩

theorem bounds (u : ℕ → Q) (k i : ℕ) (p : 0 < δ) : carry u k δ i ∈ Ico 0 δ := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < k+1
    · rw [(initial u δ b).1]
      exact ⟨le_rfl,p⟩
    rw [carry,dif_pos (le_of_not_gt b)]
    dsimp only
    split
    · exact ⟨add_nonneg (ih _ (show i-(k+1) < i by omega)).1 dist_nonneg,by assumption⟩
    exact ⟨le_rfl,p⟩

theorem nonnegative (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) :
    0 ≤ cost u k δ i := by
  unfold cost
  split <;> norm_num

theorem step (u : ℕ → Q) (k : ℕ) (δ : ℝ) (i : ℕ) :
    δ * cost u k δ (k+1+i) + carry u k δ (k+1+i) ≤
      carry u k δ i + dist (u i) (u (k+1+i)) := by
  conv_lhs => rhs; rw [carry]
  rw [cost,dif_pos (Nat.le_add_right _ _)]
  simp only [Nat.le_add_right,true_and,Nat.add_sub_cancel_left]
  split <;> linarith

end SliceOscillations.Entropy.Drift

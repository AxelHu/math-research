import CutOverlaps.PacketGainLongObserve
import CutOverlaps.PacketGainLongWindow
import CutOverlaps.PacketGainTuneReal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


open Localization
variable {L F B : ℕ}

theorem prefix_low (low : ∀ a, L*(n:ℝ) ≤ (r.piece a).cost) (w : Path q.A) (l : ℕ) :
    l*(L*(n:ℝ)) ≤ (r.path l w).cost := by
  induction l with
  | zero => rw [Nat.cast_zero,zero_mul]; exact History.Tail.cost_nn _
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih (low _)).trans (Piece.cost_lower _ _)

theorem long_enough (low : ∀ a, L*(n:ℝ) ≤ (r.piece a).cost)
    (many : B*k ≤ l*L) (z : Word q.A l) :
    B*(↑(n*k:ℕ):ℝ) ≤ (r.row z).cost := by
  have le : (B:ℝ)*k ≤ l*L := by exact_mod_cast many
  refine le_trans ?_ (prefix_low r low (MobiusOverlaps.Cuts.extend z) l)
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n)]

theorem candidate_width
    (short : ∀ a, (r.piece a).length ≤ F*n)
    (few : l ≤ k) (w : Path q.A) (a : Row X k) :
    tolerance (↑(2*F*(n*k):ℕ) * symbolCost G) ≤ (candidate r put g k l w a).width := by
  refine le_trans ?_ (Piece.width_lower _)
  apply tolerance_anti
  apply mul_le_mul_of_nonneg_right _ (generator_cost_nn G)
  apply Nat.cast_le.mpr
  let v := fun i : Fin k => put (g (block 0 k w i)) (a i)
  refine (Nat.add_le_add (r.row_length short v)
    (r.row_length short (block 0 l (shift k w)))).trans ?_
  linarith only [Nat.mul_le_mul_right (F*n) few]

theorem array_card [Fintype X] {A : ℝ} (cap : (Fintype.card X:ℝ) ≤ A) (k : ℕ) :
    (Fintype.card (Row X k):ℝ) ≤ A^k := by
  change (Fintype.card (Fin k → X):ℝ) ≤ A^k
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) cap k

theorem row_cap (G : Generators σ) (n k : ℕ) :
    ((G.family.system.letters.card:ℝ)^n)^k ≤
      (2:ℝ)^((G.family.system.letters.card:ℝ)*(n*k:ℕ)) := by
  rw [←pow_mul]
  exact Localization.spelling_cap G _

end LongRow
end DistinctPressure.PacketGain

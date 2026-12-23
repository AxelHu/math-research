import CutOverlaps.HistoryTailBalance

/-! Independent restarts of the exact stopped law. The total overshoot
is explicitly linear in the fixed number of restarts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

namespace Sep

variable (p : Sep D a)

def restart (n : ℕ) : ℕ → Draw G
  | 0 => Draw.unit G
  | k+1 => (p.stop n).append (restart n k)

theorem restart_cost (n k : ℕ) (i : (p.restart n k).A) :
    k*(n:ℝ) ≤ ((p.restart n k).piece i).cost ∧
      ((p.restart n k).piece i).cost ≤ k*n + k*(p.extra+toll D) := by
  induction k with
  | zero =>
    revert i
    simp [restart,Draw.unit,empty_cost]
  | succ k ih =>
    revert i
    rw [restart]
    rintro ⟨i,j⟩
    let U := (p.stop n).piece i
    let V := (p.restart n k).piece j
    change _ ≤ (U.join V).cost ∧ (U.join V).cost ≤ _
    have first : n ≤ U.cost ∧ U.cost ≤ n+p.extra := p.cost n i
    have rest : k*(n:ℝ) ≤ V.cost ∧ V.cost ≤ k*n+k*(p.extra+toll D) := ih j
    rw [Nat.cast_succ]
    exact ⟨by linarith only [first.1,rest.1,Piece.cost_lower U V],by
      unfold toll at rest ⊢
      linarith only [first.2,rest.2,Piece.cost_upper D U V]⟩

theorem restart_disjoint (n k : ℕ) : (p.restart n k).separated := by
  induction k with
  | zero => simp [restart,Draw.separated,Draw.unit]
  | succ k ih =>
    rw [restart]
    exact Draw.separated_append (p.disjoint n) ih

theorem restart_info (pos : 0 ≤ a) (n k : ℕ) :
    a*(k*n:ℝ) ≤ Dictionary.price (p.restart n k).ν id := by
  rw [Draw.price]
  induction k with
  | zero => simp [restart]
  | succ k ih =>
    rw [restart,Draw.info_append,Nat.cast_succ]
    linarith only [ih,(p.stop n).info_lower (p.light pos n)]

variable {g : Piece G → ℝ}

theorem walk_balanced (ok : ∀ U, p.toDraw.BalancedAt g c U)
    (n k : ℕ) (U : Piece G) : (p.walk n U k).BalancedAt g c U := by
  induction k generalizing U with
  | zero => rw [walk]; exact Draw.unit_balanced _
  | succ k ih =>
    rw [walk]
    split
    · exact Draw.unit_balanced _
    exact Draw.chain_balanced _ (ok U) (fun i => ih _)

theorem restart_balanced (ok : ∀ U, p.toDraw.BalancedAt g c U)
    (n k : ℕ) (U : Piece G) : (p.restart n k).BalancedAt g c U := by
  induction k generalizing U with
  | zero => rw [restart]; exact Draw.unit_balanced _
  | succ k ih =>
    rw [restart]
    have firstBlock : (p.stop n).BalancedAt g c U := by
      let f := fun V => g (U.join V)
      have step (V : Piece G) : p.toDraw.BalancedAt f c V := by
        simpa only [Draw.BalancedAt,Piece.join_assoc,f] using ok (U.join V)
      have h := p.walk_balanced step n n (Piece.empty G)
      simp only [Draw.BalancedAt,Piece.empty_left,f,Piece.empty_right] at h
      exact h
    exact Draw.append_balanced _ firstBlock ih

end Sep
end CutOverlaps.History.Tail

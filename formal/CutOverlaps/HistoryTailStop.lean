import CutOverlaps.HistoryTailDraw

/-! Stop the true product cost when reaching an integral level.
The recursion uses one unit of fuel per letter. Since every letter costs
at least one bit, the final draw is exact and has no truncated branch. -/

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

def walk (n : ℕ) (U : Piece G) : ℕ → Draw G
  | 0 => Draw.unit G
  | k+1 => if n ≤ U.cost then Draw.unit G else
      p.toDraw.chain (fun i => walk n (U.join (p.piece i)) k)

def stop (n : ℕ) := p.walk n (Piece.empty G) n

def extra := Finset.univ.sup' Finset.univ_nonempty (fun i => charge D (p.piece i))

theorem paid (i : p.A) : charge D (p.piece i) ≤ p.extra :=
  Finset.le_sup' (f := fun i => charge D (p.piece i)) (Finset.mem_univ i)

theorem extra_nn : 0 ≤ p.extra :=
  let i := Classical.arbitrary p.A
  (charge_nn D (p.piece i)).trans (p.paid i)

theorem walk_cost (n k : ℕ) (U : Piece G) (low : U.cost ≤ n + p.extra)
    (enough : n ≤ U.cost + k) (i : (p.walk n U k).A) :
    n ≤ (U.join ((p.walk n U k).piece i)).cost ∧
      (U.join ((p.walk n U k).piece i)).cost ≤ n + p.extra := by
  induction k generalizing U with
  | zero =>
    simp only [walk,Draw.unit,Piece.empty_right]
    simp only [Nat.cast_zero,add_zero] at enough
    exact ⟨enough,low⟩
  | succ k ih =>
    revert i
    rw [walk]
    by_cases below : (n:ℝ) ≤ U.cost
    · rw [if_pos below]
      intro i
      simp only [Draw.unit,Piece.empty_right]
      exact ⟨by assumption,low⟩
    · rw [if_neg below]
      rintro ⟨i,j⟩
      have h := p.paid i
      unfold charge toll at h
      have upper := Piece.cost_upper D U (p.piece i)
      have lower := Piece.cost_lower U (p.piece i)
      have step := p.steep i
      rw [Nat.cast_succ] at enough
      have sub := ih (U.join (p.piece i)) (by linarith only [below,upper,h])
        (by linarith only [lower,step,enough]) j
      rwa [Piece.join_assoc] at sub

theorem cost (n : ℕ) (i : (p.stop n).A) :
    n ≤ ((p.stop n).piece i).cost ∧ ((p.stop n).piece i).cost ≤ n + p.extra := by
  have h := p.walk_cost n n (Piece.empty G)
    (by rw [empty_cost]; exact add_nonneg (Nat.cast_nonneg _) p.extra_nn)
    (by rw [empty_cost,zero_add]) i
  rwa [Piece.empty_left] at h

theorem walk_pay (pos : 0 ≤ a) (n k : ℕ) (U : Piece G) (i : (p.walk n U k).A) :
    (p.walk n U k).w i ≤ tolerance (a*((U.join ((p.walk n U k).piece i)).cost-U.cost)) := by
  induction k generalizing U with
  | zero => simp [walk,Draw.unit,Piece.empty_right,tolerance]
  | succ k ih =>
    revert i
    rw [walk]
    by_cases below : (n:ℝ) ≤ U.cost
    · rw [if_pos below]
      simp [Draw.unit,Piece.empty_right,tolerance]
    rw [if_neg below]
    rintro ⟨i,j⟩
    have h := ih (U.join (p.piece i)) j
    have le := mul_le_mul (p.pay i) h ((p.walk n (U.join (p.piece i)) k).positive j).le
      (tolerance_pos _).le
    refine le.trans ?_
    rw [← Grid.tolerance_add,←mul_add,Piece.join_assoc]
    apply tolerance_anti
    apply mul_le_mul_of_nonneg_left _ pos
    simp only [Draw.chain,charge,toll]
    linarith only [Piece.cost_upper D U (p.piece i)]

theorem light (pos : 0 ≤ a) (n : ℕ) (i : (p.stop n).A) :
    (p.stop n).w i ≤ tolerance (a*n) := by
  have h := p.walk_pay pos n n (Piece.empty G) i
  rw [Piece.empty_left,empty_cost,sub_zero] at h
  exact h.trans (tolerance_anti (mul_le_mul_of_nonneg_left (p.cost n i).1 pos))

end Sep
end CutOverlaps.History.Tail

import CutOverlaps.HistoryTailRate

/-! A packet as a finite sequence of random original pieces. A stage
either contributes one independent separated draw at scale n, or
carries arbitrarily distributed auxiliary information. Costs of all
overshoots and auxiliary factors accumulate in the last real index. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

def pure (U : Piece G) : Test G := fun g => g U

def join (T R : Test G) : Test G :=
  fun g => T (fun U => R (fun V => g (U.join V)))

theorem left (T : Test G) : join (pure (Piece.empty G)) T = T := by
  funext g
  simp only [join,pure,Piece.empty_left]

theorem right (T : Test G) : join T (pure (Piece.empty G)) = T := by
  funext g
  simp only [join,pure,Piece.empty_right]

theorem assoc (T R Q : Test G) : join (join T R) Q = join T (join R Q) := by
  funext g
  simp only [join,Piece.join_assoc]

structure Slot (D : Distortion.Data G.map Line.segment) (n : ℕ) (a : ℝ)
    (s : ℕ) (c : ℝ) where
  A : Type
  [finite : Fintype A]
  [live : Nonempty A]
  w : A → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  piece : A → Piece G
  single : s ≤ 1
  extra : 0 ≤ c
  deep : ∀ i, s*(n:ℝ) ≤ (piece i).cost
  width : ∀ i, charge D (piece i) ≤ s*n+c
  light : s = 1 → ∀ i, w i ≤ tolerance a
  gap : s = 1 → ∀ i j, i ≠ j → ∀ x y : unitInterval,
    tolerance (n+c) ≤ dist ((piece i).act x) ((piece j).act y)

attribute [instance] Slot.finite Slot.live

variable {s : ℕ} {T R : Test G}

def Slot.follow (S : Slot D n a s c) (tail : S.A → Test G) : Test G :=
  fun g => ∑ i, S.w i * tail i (fun U => g ((S.piece i).join U))

theorem Slot.average (S : Slot D n a s c) {f : S.A → ℝ}
    (le : ∀ i, f i ≤ b) : ∑ i, S.w i * f i ≤ b := by
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (le i) (S.nn i))).trans_eq ?_
  rw [←Finset.sum_mul,S.total,one_mul]

inductive Tape (D : Distortion.Data G.map Line.segment) (n : ℕ) (a : ℝ) :
    ℕ → ℝ → Test G → Prop
  | nil {c : ℝ} (nn : 0 ≤ c) : Tape D n a 0 c (pure (Piece.empty G))
  | put {s k : ℕ} {c e : ℝ} (S : Slot D n a s c) {tail : S.A → Test G}
      (rest : ∀ i, Tape D n a k e (tail i)) :
      Tape D n a (s+k) (c+e) (S.follow tail)

theorem Tape.extra (h : Tape D n a k c T) : 0 ≤ c := by
  induction h with
  | nil nn => exact nn
  | put S _ ih => exact add_nonneg S.extra (ih (Classical.arbitrary _))

theorem Tape.weaken (h : Tape D n a k c T) (le : c ≤ b) :
    Tape D n a k b T := by
  induction h generalizing b with
  | nil hn => exact .nil (hn.trans le)
  | @put s k c e S tail _ ih =>
    have eq : b = c+(b-c) := by ring
    rw [eq]
    exact .put S (fun i => ih i (by linarith only [le]))

theorem Tape.concat (h : Tape D n a k c T) (r : Tape D n a l d R) :
    Tape D n a (k+l) (c+d) (join T R) := by
  induction h with
  | nil nn =>
    rw [left,Nat.zero_add]
    exact r.weaken (le_add_of_nonneg_left nn)
  | @put s k c e S tail _ ih =>
    have eq : join (S.follow tail) R = S.follow (fun i => join (tail i) R) := by
      funext g
      simp only [join,Slot.follow,Piece.join_assoc]
    rw [eq,add_assoc,add_assoc]
    exact .put S ih

end CutOverlaps.History.Tail

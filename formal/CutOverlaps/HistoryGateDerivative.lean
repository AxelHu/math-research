import CutOverlaps.HistoryGateSignal

/-! Forward analytic estimates at every input, including endpoints.
The correction depends only on revealed coordinates and the input. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Angles
variable {X Y W : Type} (A : X → Piece G) (R : Y → Piece G) (B : W → Piece G)
    (L : Bool → Piece G) (T : Fin J → Piece G)

def advance (y : unitInterval) : {m : ℕ} → (Fin m → MultiEnv X Y J × Bool) → unitInterval
  | 0, _ => y
  | _+1, s => (A (s 0).1.1.1).act 0

def offset (y : unitInterval) : {m : ℕ} → (Fin m → MultiEnv X Y J × Bool) → ℝ
  | 0, _ => 0
  | _+1, s => logD (R (s 0).1.1.2) (advance A y (Fin.tail s)) +
      offset y (Fin.tail s)

abbrev next (u : GroupGain.Draw (MultiEnv X Y J) W (M+1)) :
    GroupGain.Draw (MultiEnv X Y J) W M := (Fin.tail u.1,Fin.tail u.2)

theorem composite_step (u : GroupGain.Draw (MultiEnv X Y J) W (M+1)) :
    composite A R B L T (M+1) u = (summand A R B L T (u.1 0) (u.2 0)).join
      (composite A R B L T M (next u)) := rfl

theorem advanced (deep : ∀ x, (n:ℝ) ≤ (A x).cost)
    (u : GroupGain.Draw (MultiEnv X Y J) W M) (y : unitInterval) :
    dist ((composite A R B L T M u).act y) (advance A y u.1) ≤ period n := by
  cases M with
  | zero =>
    change dist y y ≤ _
    rw [dist_self]
    exact (period_pos n).le
  | succ M =>
    rw [composite_step]
    exact (Tail.span _ _ _).trans (tolerance_anti (deep _))

theorem logD_close (D : Distortion.Data G.map Line.segment) (P : Piece G)
    {x y : unitInterval} (small : dist x y ≤ period n) :
    |logD P x - logD P y| ≤ D.rate / Real.log 2 * period n :=
  (P.spells.log_slope D y.property x.property).trans
    (mul_le_mul_of_nonneg_left small (div_nonneg D.rate_nonneg log_two_pos.le))

theorem summand_formula (s : MultiEnv X Y J × Bool) (w : W) (y : unitInterval) :
    logD (summand A R B L T s w) y =
      logD ((A s.1.1.1).join ((L s.2).join ((T s.1.2).join (B w)))) ((R s.1.1.2).act y) +
      logD (R s.1.1.2) y := by
  rw [← logD_join]
  simp only [summand,Piece.join_assoc]

theorem selected_step (Z : MultiEnv X Y J → Bool → W → ℝ)
    (u : GroupGain.Draw (MultiEnv X Y J) W (M+1)) :
    GroupGain.selected Z (M+1) u =
      Z (u.1 0).1 (u.1 0).2 (u.2 0) + GroupGain.selected Z M (next u) := by
  rw [GroupGain.selected,Fin.sum_univ_succ]
  rfl

theorem derivative_bound (D : Distortion.Data G.map Line.segment)
    (first : ∀ x, (n:ℝ) ≤ (A x).cost) (last : ∀ y, (n:ℝ) ≤ (R y).cost)
    (M : ℕ) (u : GroupGain.Draw (MultiEnv X Y J) W M) (y : unitInterval) :
    |logD (composite A R B L T M u) y -
      (GroupGain.selected (signal A R B L T) M u + offset A R y u.1)| ≤
        2*M*(D.rate / Real.log 2) * period n := by
  induction M with
  | zero =>
    change |logD (Piece.empty G) y - (GroupGain.selected _ 0 u + 0)| ≤ _
    simp [logD_slope,slope_empty,GroupGain.selected]
  | succ M ih =>
    let v := next u
    let z := (composite A R B L T M v).act y
    let s := u.1 0
    let P := (A s.1.1.1).join ((L s.2).join ((T s.1.2).join (B (u.2 0))))
    have left := logD_close D P ((Tail.span (R s.1.1.2) z 0).trans
      (show tolerance (R s.1.1.2).cost ≤ period n from tolerance_anti (last _)))
    have right := logD_close D (R s.1.1.2) (advanced A R B L T first v y)
    have tail := ih v
    rw [composite_step,logD_join,summand_formula,selected_step,offset,Nat.cast_succ]
    change |logD P ((R s.1.1.2).act z) + logD (R s.1.1.2) z +
        logD (composite A R B L T M v) y -
        (logD P ((R s.1.1.2).act 0) + GroupGain.selected (signal A R B L T) M v +
          (logD (R s.1.1.2) (advance A y v.1) + offset A R y v.1))| ≤ _
    change |logD (R s.1.1.2) z - _| ≤ _ at right
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp left,abs_le.mp right,abs_le.mp tail]

end CutOverlaps.History.Gate

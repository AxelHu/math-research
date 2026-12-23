import CutOverlaps.HistoryPosteriorShort

/-! Condition first on an arbitrary template. Its positive support
carries the joint source and guard laws on possibly different types.
The two laws factor only after conditioning on this template. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

namespace Template

variable {B : Type*} [Fintype B] {Y U : B → Type*}
    [∀ b, Fintype (Y b)] [∀ b, Fintype (U b)] [Fintype I]
    {w : B → ℝ} {P : ∀ b, Y b → ℝ} {Q : ∀ b, U b → ℝ}
    {coarse : ∀ b, Y b → C} {fine : ∀ b, Y b → I → A}
    {report : ∀ b, U b → Y b → Z} {L M a : ℝ} {n : ℕ}
    (hw : ∀ b, 0 ≤ w b)
    (hp : ∀ b x, 0 < P b x) (hq : ∀ b g, 0 ≤ Q b g)
    (one : ∀ b, ∑ x, P b x = 1) (unit : ∀ b, ∑ g, Q b g = 1)
    (collision_bound : ∀ b x y, coarse b y = coarse b x →
      collision (Q b) (report b) x y ≤ tolerance (L*hamming (fine b x) (fine b y)))

include hw hp hq one unit collision_bound

theorem sandwich :
    L * ∑ i, ∑ b, w b * disagreement (P b) (Q b) (coarse b) (report b) (fine b) i ≤
      ∑ b, w b * information (P b) (Q b) (withCoarse (coarse b) (report b)) ∧
    ∑ b, w b * information (P b) (Q b) (withCoarse (coarse b) (report b)) ≤
      ∑ b, w b * reported (P b) (Q b) (coarse b) (report b) := by
  have both (b : B) := hamming_bound (hp b) (hq b) (one b) (unit b)
    (v := fine b) (c := coarse b) (z := report b) (collision_bound b)
  constructor
  · rw [sum_comm,mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [←mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (both b).1 (hw b)
  · exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (both b).2 (hw b)

theorem labels [Fintype C] [Fintype A] [Nonempty A] (norm : ∑ b, w b = 1)
    (s : Finset I)
    (known : ∀ b x y, coarse b y = coarse b x → ∀ i ∉ s, fine b x i = fine b y i)
    (pos : 0 < L) (wide : 1 ≤ M) (card : (Fintype.card A:ℝ) ≤ M^n) (nn : 0 ≤ a) :
    ∑ b, w b * conditional (P b) (coarse b) (fine b) ≤
      factor M n a L * (∑ b, w b * reported (P b) (Q b) (coarse b) (report b)) +
      s.card * slack a n := by
  have le := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
    (short (hp b) (hq b) (one b) (unit b) (c := coarse b) (z := report b)
      (v := fine b) s (known b) (collision_bound b) pos wide card nn) (hw b)
  simp only [mul_add,sum_add_distrib,←sum_mul,norm,one_mul] at le
  refine le.trans_eq ?_
  rw [mul_sum]
  exact congrArg (· + s.card * slack a n) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end Template

end CutOverlaps.History.Posterior

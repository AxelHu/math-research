import CutOverlaps.PacketGainTrials
import CutOverlaps.PacketGainRowBudget

/-! Transfer the original low- and middle-range measurements to
the common translated information curve. All these losses are
bounded by one three-element list per test. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {n m J : ℕ}
    [MetricSpace (Scale.Support S n)] (q : Source K)
    (u : q.A → Scale.Support S n) (R U V : Cells (Path q.A))

def shifted_readings (width η error : ℝ) (j : ℕ) :=
  let h := Defect.resolution n j
  reading q.paths (words q.A 1) (symbol u) R U V (classes q u (h/8))
    (classes q u (2*h)) (q.gate (h/2)) width η error

variable {Q : Packet} {width η error D θ ζ C : ℝ} {p : α → ℝ}

theorem shifted_trials (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n p x)
    (extras : (words q.A 1).refines (U.pair V))
    (target : (symbol u).refines R)
    (coarse : (classes q u (Defect.resolution n 0 / 8)).refines R)
    (free : Separate q.paths (symbol u) (U.pair V)) (segments : Separate q.paths U V)
    (err : 0 ≤ error) (wide : η * width ≤ θ * n)
    (new : (D - η) * width ≤ entropy q.paths univ U (blank _))
    (old : m * Q.information ≤ entropy q.paths univ V (blank _) + error)
    (posterior : entropy q.paths univ (base R U V) (q.atScale (Defect.resolution n 0/2)) ≤
      3 * θ * n + error)
    (middle : ∀ j < J, let h := Defect.resolution n j
      (1 - θ) * entropy q.paths univ (classes q u (h/8)) R ≤
        cmi q.paths (symbol u) ((base R U V).pair (q.atScale (h/2))) R + error)
    (cost : q.data.lyapunov ≤ Pressure.meanLoss (S.maps n) p S.scale + m * Q.lyapunov +
      width + 7 * θ * n * (-Pressure.bits S.lo) + error)
    (guards : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b ≤ (((S.letters.card : ℝ) ^ 2 * 8) ^ n)⁻¹ ∧
      ∀ t : ℝ, n ≤ t → Nonempty (Scale.RowTest (Scale.law S n p) q.track
        ((S.letters.card : ℝ) ^ n) b θ ζ C t)) :
    Scale.Trials S p Q q.data n m J D θ ζ C q.track (shifted_readings q u R U V width η (error+three)) := by
  refine ⟨q.track_mono,q.track_le,?_,?_,?_,fun _ _ => rfl,guards⟩
  · intro j hj
    have le := first_window n j
    have ref := (classes_refine q u (div_le_div_of_nonneg_right le
      (by norm_num : (0:ℝ) ≤ 8))).trans coarse
    have high := classes_refine q u (show Defect.resolution n j / 8 ≤
      2 * Defect.resolution n j by linarith only [Defect.resolution_nonneg n j])
    have low := q.atScale_refines (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2))
    let t := Defect.resolution n j / 2
    have paid := observe_cost q.paths (base R U V) (blank _) (q.gate t) (q.atScale t)
    rw [pair_unit,pair_unit] at paid
    have past := (entropy_mono _ MeasurableSet.univ _ low).trans posterior
    have decoded : entropy q.paths univ (base R U V) (q.gate t) ≤ 3*θ*n + (error+three) :=
      paid.trans ((add_le_add past (q.transfer_ordinary t)).trans_eq (add_assoc _ _ _))
    have mid := (middle j hj).trans
      (add_le_add (q.to_ordinary R (base R U V) (symbol u) t) le_rfl)
    rw [add_assoc,add_comm three error] at mid
    have slack : error ≤ error + three := le_add_of_nonneg_right three_nonneg
    exact local_tests q.paths (symbol_known u) extras target ref high free segments
      (add_nonneg err three_nonneg) wide new (old.trans (add_le_add le_rfl slack))
      decoded mid (q.track_le _) (cost.trans (add_le_add le_rfl slack))
  · exact fun _ _ => component_price q.ν u law _ _
  · exact fun _ _ => component_price q.ν u law _ _

end DistinctPressure.PacketGain

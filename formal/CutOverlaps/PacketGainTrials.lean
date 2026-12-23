import CutOverlaps.PacketGainSource
import CutOverlaps.PacketGainJoin

/-! Assemble all members of the finite search for a short gap at
once. A single bound on the posterior at the first observation
resolution suffices for every member of the search. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {n m J : ℕ}
    [MetricSpace (Scale.Support S n)] (q : Source K)
    (u : q.A → Scale.Support S n) (R U V : Cells (Path q.A))

def classes (t : ℝ) := symbol (Scale.part ((S.letters.card : ℝ)^n) t ∘ u)

def readings (width η error : ℝ) (j : ℕ) :=
  let h := Defect.resolution n j
  reading q.paths (words q.A 1) (symbol u) R U V (classes q u (h/8))
    (classes q u (2*h)) (q.atScale (h/2)) width η error

theorem classes_refine {s t : ℝ} (le : s ≤ t) :
    (classes q u t).refines (classes q u s) := by
  have pos : (0 : ℝ) < S.letters.card := Nat.cast_pos.mpr S.nonempty.card_pos
  exact fun _ _ h => Scale.part_nested (pow_pos pos n) le h

theorem first_window (n j : ℕ) : Defect.resolution n 0 ≤ Defect.resolution n j := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.zero_le j) 1)

variable {Q : Packet} {width η error D θ ζ C : ℝ} {p : α → ℝ}

theorem trials (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n p x)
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
      ∀ t : ℝ, n ≤ t → Nonempty (Scale.RowTest (Scale.law S n p) q.curve
        ((S.letters.card : ℝ) ^ n) b θ ζ C t)) :
    Scale.Trials S p Q q.data n m J D θ ζ C q.curve (readings q u R U V width η error) := by
  refine ⟨q.curve_mono,q.curve_le,?_,?_,?_,fun _ _ => rfl,guards⟩
  · intro j hj
    have le := first_window n j
    have ref := (classes_refine q u (div_le_div_of_nonneg_right le
      (by norm_num : (0:ℝ) ≤ 8))).trans coarse
    have high := classes_refine q u (show Defect.resolution n j / 8 ≤
      2 * Defect.resolution n j by linarith only [Defect.resolution_nonneg n j])
    have low := q.atScale_refines (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2))
    exact local_tests q.paths (symbol_known u) extras target ref high free segments err wide
      new old ((entropy_mono _ MeasurableSet.univ _ low).trans posterior)
      (middle j hj) (q.curve_le _) cost
  · exact fun _ _ => component_price q.ν u law _ _
  · exact fun _ _ => component_price q.ν u law _ _

end DistinctPressure.PacketGain

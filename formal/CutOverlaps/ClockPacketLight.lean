import CutOverlaps.PairBudgetTree
import CutOverlaps.ClockPacketScaleBill

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Step Phase Decision
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {O P Q : Cells Ω} {β : ℝ} {x y : Ω}

def light (O P Q : Cells Ω) (β : ℝ) :=
  {x | divergence μ O (Q.atPoint x) (P.atPoint x) < reward 1 β * μ.real (Q.atPoint x)}

omit [IsFiniteMeasure μ] in
theorem light_meas (O : Cells Ω) (r : Q.refines P) (β : ℝ) :
    MeasurableSet (light μ O P Q β) := by
  apply Angles.cells_measurable Q
  intro x hx y hy
  simp only [light,mem_setOf_eq,Q.stable hy,P.stable (r x hy)]
  exact hx

variable {μ}

theorem light_mass (r : Q.refines P) (hx : x ∈ light μ O P Q β) : 0 < μ.real (Q.atPoint x) := by
  have pos := (divergence_nonneg μ (P.meas x) (Q.meas x) (r x) O).trans_lt hx
  exact lt_of_le_of_ne measureReal_nonneg (by
    intro e
    rw [←e,mul_zero] at pos
    exact (lt_irrefl _ pos))

theorem light_test (r : Q.refines P) (hb : 0 < β) (ub : β ≤ 1)
    (hx : x ∈ light μ O P Q β) {g : Ω → ℝ} (hg : O.Known g)
    (unit : ∀ z, g z ∈ Icc 0 1) :
    |Step.mean μ (Q.atPoint x) g - Step.mean μ (P.atPoint x) g| < β/2 := by
  let z := Step.mean μ (Q.atPoint x) g - Step.mean μ (P.atPoint x) g
  change |z| < _
  have pay (a : ℝ) (ha : |a| ≤ 1/2) (hz : β^2/32 ≤ a*z - 2*a^2) : False := by
    change divergence μ O (Q.atPoint x) (P.atPoint x) < reward 1 β * μ.real (Q.atPoint x) at hx
    apply hx.not_ge
    rw [reward,mul_comm _ (μ.real _),one_mul,←mul_div_assoc,div_le_iff₀ log_two_pos]
    exact (mul_le_mul_of_nonneg_left hz measureReal_nonneg).trans
      (tilt μ (P.meas x) (Q.meas x) (r x) (light_mass r hx) hg unit ha)
  rw [abs_lt]
  constructor
  · by_contra! h
    exact pay (-(β/8)) (by rw [abs_le]; constructor <;> linarith)
      (by nlinarith only [mul_le_mul_of_nonneg_left h hb.le])
  by_contra! h
  exact pay (β/8) (by rw [abs_le]; constructor <;> linarith)
    (by nlinarith only [mul_le_mul_of_nonneg_left h hb.le])

theorem light_pair (r : Q.refines P) (hb : 0 < β) (ub : β ≤ 1)
    (hx : x ∈ light μ O P Q β) (hy : y ∈ light μ O P Q β) (same : y ∈ P.atPoint x)
    {g : Ω → ℝ} (hg : O.Known g) (unit : ∀ z, g z ∈ Icc 0 1) :
    Step.mean μ (Q.atPoint y) g - Step.mean μ (Q.atPoint x) g < β := by
  have a := (abs_lt.mp (light_test r hb ub hx hg unit)).1
  have b := (abs_lt.mp (light_test r hb ub hy hg unit)).2
  rw [P.stable same] at b
  linarith only [a,b]

end DistinctPressure.PacketGain.Clock

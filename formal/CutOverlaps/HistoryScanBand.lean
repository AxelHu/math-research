import CutOverlaps.HistoryScanCosts

/-! Product estimates and concentration at the mean loss.
Only the actual complex maps enter the band. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} {d h M : ℝ}

structure Band (q : Pack A) (φ : A → ℂ → ℂ) (I : Set ℂ) (l a b : ℕ) (T : Set (Path q.R)) : Prop where
  meas : MeasurableSet T
  upper : ∀ x ∈ T, ∀ y ∈ I, ∀ z ∈ I,
    dist (composeMaps (q.map φ) l x y) (composeMaps (q.map φ) l x z) ≤ period a * dist y z
  lower : ∀ x ∈ T, ∀ y ∈ I, ∀ z ∈ I,
    dist y z ≤ (2:ℝ)^b * dist (composeMaps (q.map φ) l x y) (composeMaps (q.map φ) l x z)

variable (c : Costs q φ I d h M)
include c

theorem Costs.range (a : q.R) : charge q φ a ∈ Icc 0 M :=
  ⟨c.positive a,(c.bounded a).2⟩

theorem Costs.expectation : Clock.mean (records q) (charge q φ) ∈ Icc h M := by
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono (integrable_const h) (Integrable.of_finite (f := charge q φ) (μ := q.ν))
        (fun x => (c.bounded x).1))
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono (Integrable.of_finite (f := charge q φ) (μ := q.ν)) (integrable_const M)
      (fun x => (c.bounded x).2))

theorem Costs.width_gap :
    0 ≤ Clock.mean (records q) (charge q φ) - width q φ ∧
    Clock.mean (records q) (charge q φ) - width q φ ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (integral_nonneg c.positive)),
    by unfold width; linarith only [Nat.lt_floor_add_one (Clock.mean (records q) (charge q φ))]⟩

theorem Costs.product (l : ℕ) (x : Path q.R) {y z : ℂ}
    (hy : y ∈ I) (hz : z ∈ I) :
    tolerance (Clock.total (records q) (charge q φ) l x + l*d) * dist y z ≤
      dist (composeMaps (q.map φ) l x y) (composeMaps (q.map φ) l x z) ∧
    dist (composeMaps (q.map φ) l x y) (composeMaps (q.map φ) l x z) ≤
      tolerance (Clock.total (records q) (charge q φ) l x - l*d) * dist y z := by
  induction l generalizing y z with
  | zero => simp [composeMaps,tolerance,Clock.total]
  | succ l ih =>
    have first := ih (c.forward (x l) hy) (c.forward (x l) hz)
    have last := c.letter (x l) _ hy _ hz
    have r : Clock.total (records q) (charge q φ) (l+1) x = Clock.total (records q) (charge q φ) l x + charge q φ (x l) :=
      Finset.sum_range_succ _ _
    have a : Clock.total (records q) (charge q φ) (l+1) x + (↑(l+1 : ℕ):ℝ)*d =
        (Clock.total (records q) (charge q φ) l x + l*d) + (charge q φ (x l) + d) := by rw [r,Nat.cast_succ]; ring
    have b : Clock.total (records q) (charge q φ) (l+1) x - (↑(l+1 : ℕ):ℝ)*d =
        (Clock.total (records q) (charge q φ) l x - l*d) + (charge q φ (x l) - d) := by rw [r,Nat.cast_succ]; ring
    rw [a,b,Grid.tolerance_add _ (charge q φ (x l) + d),
      Grid.tolerance_add _ (charge q φ (x l) - d),mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left last.1 (tolerance_pos _).le).trans first.1,
      first.2.trans (mul_le_mul_of_nonneg_left last.2 (tolerance_pos _).le)⟩


end CutOverlaps.History.Sets.Scan

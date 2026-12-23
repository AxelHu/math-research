import CutOverlaps.HistoryScanBudget
import CutOverlaps.PlaceSelectSpliceLoss

/-! The dimension gap is used only through the limiting
information. Integrating the common distortion inequality
compares the exponent to the central row resolution. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

include p in
theorem exponent (δ : Distortion.Data φ I) :
    q.chi φ ≤ width q φ + (Shield.toll δ+1) := by
  let c := charge q φ
  let u (x : Path q.R) := c (x 0)
  have int : Integrable u q.paths := by
    have h : ∀ᵐ x ∂q.paths, ‖u x‖ ≤ (Finset.univ.image (fun a => ‖c a‖)).sum id := by
      filter_upwards with x
      exact Finset.single_le_sum (f := id) (fun z hz => by
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
        exact norm_nonneg _) (Finset.mem_image.mpr ⟨x 0,Finset.mem_univ _,rfl⟩)
    exact Integrable.of_bound ((measurable_of_finite c).comp
      (measurable_pi_apply (0:ℤ))).aestronglyMeasurable _ h
  have bound (x : Path q.R) : q.speed φ x ≤ u x + Shield.toll δ :=
    Shield.variation p δ (q.word (x 0)) (q.point_mem p _) (interior_subset p.room)
  have scalar : (∫ x, u x ∂q.paths) = Clock.mean (records q) c := by
    simpa only [Clock.part,Nat.cast_zero] using Clock.part_mean (records q) c 0
  have total := integral_mono (q.integrable p) (int.add (integrable_const (Shield.toll δ))) bound
  simp only [Pi.add_apply] at total
  rw [integral_add int (integrable_const _),scalar,integral_const,probReal_univ,one_smul] at total
  refine total.trans ?_
  change Clock.mean (records q) c + Shield.toll δ ≤ ⌊Clock.mean (records q) c⌋₊ + _
  linarith only [Nat.lt_floor_add_one (Clock.mean (records q) c)]

theorem baseline (δ : Distortion.Data φ I) :
    q.limit p ≤ (dimH K).toReal * (width q φ + (Shield.toll δ+1)) :=
  (q.rate p).2.trans (mul_le_mul_of_nonneg_left (exponent q p δ) ENNReal.toReal_nonneg)


end CutOverlaps.History.Sets.Scan

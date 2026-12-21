import CutOverlaps.CutRead

/-! Distances of sums of scalar coordinates are bounded
by the sum of the corresponding input distances. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Narrow

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω)

theorem spread_le {E H : Type*} [PseudoMetricSpace E] [PseudoMetricSpace H]
    (X : Ω → E) (Y : Ω → H) (h : ∀ x y, dist (X x) (X y) ≤ dist (Y x) (Y y)) :
    spread μ C X ≤ spread μ C Y :=
  integral_mono Integrable.of_finite Integrable.of_finite fun x =>
    integral_mono Integrable.of_finite Integrable.of_finite (h x)

theorem spread_add (T : Finset J) (g : J → Ω → ℝ) :
    spread μ C (fun x => ∑ j ∈ T, g j x) ≤ ∑ j ∈ T, spread μ C (g j) := by
  unfold spread
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun y => ?_
  simp only [dist_eq_norm,←sum_sub_distrib]
  exact norm_sum_le _ _

variable {K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K))

theorem coordinate_le (C : Set (Samples p)) (i : Fin m) (k : K) :
    spread (copies p) C (component p i k) ≤
      spread (copies p) C (fun x => (p i).value (x i)) :=
  spread_le _ _ _ _ fun x y => PiLp.dist_apply_le ((p i).value (x i)) ((p i).value (y i)) k

end CutOverlaps.Dictionary.Narrow

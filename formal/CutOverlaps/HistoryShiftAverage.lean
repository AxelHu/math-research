import CutOverlaps.HistoryShiftGrid
import CutOverlaps.HistoryShiftLedger
import CutOverlaps.HistoryStageFair

/-! Average the real difference, first in the short shift and then
over the visible prefix and suffix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

variable (Z : Gate.MultiEnv X Y J → Bool → W → ℝ)
    (f : Y → W → unitInterval) (g : X × Fin J → unitInterval → ℝ)
    (control : Controlled g c)
    (eq : ∀ x y j w, Z ((x,y),j) false w - Z ((x,y),j) true w = g (x,j) (f y w))

include control eq in
omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem total (F : ℕ) (δ : ℝ) (le : J ≤ m) (x : X) (y : Y) :
    F*(δ*J) ≤ (∑ j, increment τ Z m F ((x,y),j)) +
      J*(2*fee c) + loss (τ.map (f y)) J F δ m := by
  refine (low (τ.map (f y)) F δ le).trans (add_le_add ?_ le_rfl)
  have pay : (J:ℝ)*(2*fee c) = ∑ _ : Fin J, 2*fee c := by simp
  rw [pay,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have l : j.val ≤ m := j.isLt.le.trans le
  have a := (abs_le.mp (shifted τ (f y) g control x j l)).2
  have b := (abs_le.mp (shifted τ (f y) g control x j (l.trans (Nat.le_add_right m F)))).1
  have same : (fun w => Z ((x,y),j) false w - Z ((x,y),j) true w) = g (x,j) ∘ f y :=
    funext (eq x y j)
  rw [increment,same]
  linarith only [a,b]

abbrev env (μ : Measure X) (ν : Measure Y) (J : ℕ) :=
  (μ.prod ν).prod (Cylinder.coin J)

include control eq in
theorem average [NeZero J] (F : ℕ) (δ : ℝ) (le : J ≤ m) :
    F*(δ*J) ≤ J*(∫ s, increment τ Z m F s ∂env μ ν J) +
      J*(2*fee c) +
      ∫ s, loss (τ.map (f s.1.2)) J F δ m ∂env μ ν J := by
  have coin := ((Cylinder.fair_coin J).right (μ.prod ν)).map Prod.fst
  have shift : (J:ℝ)*(∫ s, increment τ Z m F s ∂env μ ν J) =
      ∫ s, ∑ j, increment τ Z m F (s.1,j) ∂env μ ν J :=
    coin (fun z j => increment τ Z m F (z,j))
  rw [shift]
  have a := integral_mono (μ := env μ ν J) (integrable_const (F*(δ*J)))
    Integrable.of_finite (fun s => total τ Z f g control eq F δ le s.1.1 s.1.2)
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    integral_const,probReal_univ,one_smul,one_smul] at a
  exact a

end CutOverlaps.History.Shift

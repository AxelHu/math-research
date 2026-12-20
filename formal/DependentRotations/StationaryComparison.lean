import DependentRotations.PowerDrop
import DependentRotations.WeakIndex

/-!
# A single word law for every test on the inverse coset

The ratio net is an input about the group and generators. The source only
supplies stationary cylinder probabilities and their two-sided comparison.
In particular neither a mixing rate nor a projection estimate is an input.
-/

noncomputable section
namespace DependentRotations.Mixing.CosetData

open MeasureTheory Filter WeakFourth

variable {I G K α ι : Type*} [Group I] [Group K] [Group G] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ} (c : CosetData K I μ d)
  [Fintype α] [Fintype ι] [MeasurableMul G] [TopologicalSpace G] [ContinuousMul G]
  [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {a : α → K} {p : List α → ℝ} {C B A P : ℝ} {b : ℕ} {chart : G → ι → ℝ}

theorem stationary_comparison (hs : StationaryWords p) (h : WordSource p C)
    (hb : 0 < b) (hn : c.GroupNets a b)
    (H : Subgroup I) [H.FiniteIndex] [IsMulCommutative H]
    (hchart : BoxChart d chart B) (hd : ∀ g, 0 ≤ d 1 g)
    (hi : ∀ x g g', d (x*g) (x*g') = d g g')
    (hm : ∀ r, MeasurableSet (closedBall d 1 r)) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : K → ℝ, c.Test F ((m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (wordValue a (List.ofFn w))⁻¹ -
            ∫ g, F ((wordValue a (List.ofFn w))⁻¹ * c.incl g) ∂μ)| ≤ (m:ℝ)^(-A) := by
  exact c.compare h hs.pos hb (exponent_pos (angle_range h.one_le).2)
    (by norm_num : (0 : ℝ) ≤ 49152)
    (hs.power_drop h (c.outside a) b) hn (c.polynomial_of_finite_index a H)
    hchart hd hi hm hA hP

end DependentRotations.Mixing.CosetData

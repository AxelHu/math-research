import SliceOscillations.Averages

/-! Independent reader statements. Angles use unnormalized volume on (0,π].
The count in inverse_intervals runs over every word, including misses. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open GPExceptionalDirections

theorem signed_energy {h : Stream → ℝ} (m : Measurable h) (b : ∀ x, |h x| ≤ 1)
    (z : ∫ x, h x ∂productLaw 169 = 0) (n : ℕ) :
    |∫ a : Stream × Stream,
        (dist (tiny.code a.1) (tiny.code a.2))⁻¹ *
          h (GPProjectedCylinders.drop n a.1) * h (GPProjectedCylinders.drop n a.2)
      ∂(productLaw 169).prod (productLaw 169)| ≤ 9 * ((125:ℝ)/169)^n :=
  Energy.signed (h := h) ⟨m,b,z⟩ n

theorem angular {h : Stream → ℝ} (m : Measurable h) (b : ∀ x, |h x| ≤ 1)
    (z : ∫ x, h x ∂productLaw 169 = 0) :
    let g := fun n => ActualDensity.value (Centred.suffix n h)
    (∀ n, Measurable (g n) ∧
      (∀ θ : ℝ, ∀ᵐ y ∂volume, g n (θ,y) = ActualDensity.slope (Centred.suffix n h) θ y) ∧
      (∫⁻ a, ENNReal.ofReal (g n a ^ 2) ∂Decay.plane) ≤
        ENNReal.ofReal (9 * ((125:ℝ)/169)^n)) ∧
    ∀ᵐ a ∂Decay.plane, Tendsto (fun n => g n a) atTop (𝓝 0) := by
  have mh : Centred.Mark h := ⟨m,b,z⟩
  exact ⟨fun n => ⟨ActualDensity.observable (AveragedEnergy.from_mark mh n),
    ActualDensity.identified (AveragedEnergy.from_mark mh n),ActualDensity.decay mh n⟩,
    ActualDensity.pointwise mh⟩

theorem finite_width {h : Stream → ℝ} (m : Centred.Mark h) (n : ℕ)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (small : d ≤ c * (125:ℝ)⁻¹^n) :
    (∫ a, Regularized.densityAt (Centred.suffix n h) d a ^ 2 ∂Decay.plane) ≤
      9 * (1 + (2*Real.pi + 1)*(1+c)) * ((125:ℝ)/169)^n := by
  rw [inv_pow] at small
  exact Windows.integrated m hd hc small

theorem inverse_intervals :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi), ∀ᵐ y ∂volume, ∀ l u : ℝ, l ≤ u →
      let v := Circle.exp θ
      Tendsto (fun n : ℕ => ((125:ℝ)/169)^n *
        ((Finset.univ.filter (fun w : Word n =>
          (y - project v (tiny.wordMap n w 0)) / radius n ∈ Icc l u)).card : ℝ))
        atTop (𝓝 ((u-l) * ((sigma v).rnDeriv volume y).toReal)) := by
  filter_upwards [Intervals.all] with θ h
  filter_upwards [h] with y law l u hlu
  refine (law l u hlu).congr' (Eventually.of_forall fun n => ?_)
  unfold Offsets.interval OffsetCount.mass
  congr 3
  ext w
  rw [Offsets.selected_iff,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rfl

theorem limiting_direction :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi), ∀ᵐ y ∂volume,
      let v := Circle.exp θ
      ∀ (s : ℕ → ℕ) (u : Circle), Tendsto s atTop atTop →
        Tendsto (fun j => v * spin (s j)) atTop (𝓝 u) →
        limsup (fun j => budget v (s j) y) atTop ≤
          volume (N u) * (sigma v).rnDeriv volume y := by
  filter_upwards [Intervals.all] with θ h
  filter_upwards [h,Measure.rnDeriv_lt_top (sigma (Circle.exp θ)) volume] with y law finite
  exact fun _ _ hs hu => Along.limit law finite.ne hs hu

theorem common :
    ∃ C : ℝ≥0∞, 0 < C ∧ (∃ u : Circle, C ≤ volume (N u)) ∧
      C ≤ ENNReal.ofReal (2 * (6 * Real.sqrt 2 / (1-(125:ℝ)⁻¹))) ∧
      ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C := Peaks.sharpened

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : (X → ℝ) → X → ℝ}

theorem maximal (p : Forward.Stationary μ P) {r : ℕ → X → ℝ}
    (o : Forward.Orbit μ P r) {t : ℝ} (ht : 0 < t) :
    μ {x | ∃ n : ℕ, t < (n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, r j x} ≤
      ENNReal.ofReal ((∫ x, r 0 x ∂μ) / t) := Maximal.weak p o ht

theorem transfer (p : Forward.Stationary μ P) {D : ℕ → X → ℝ}
    (a : ∀ ε : ℝ, 0 < ε → ∃ r, Forward.Orbit μ P r ∧ (∫ x, r 0 x ∂μ) < ε ∧
      ∀ᵐ x ∂μ, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
        ∀ n, |D n x| ≤ u n + r n x) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, |D i x|) atTop (𝓝 0) := Transfer.cesaro p a

end SliceOscillations.Averages.Statement

#print axioms SliceOscillations.Averages.Statement.signed_energy
#print axioms SliceOscillations.Averages.Statement.angular
#print axioms SliceOscillations.Averages.Statement.finite_width
#print axioms SliceOscillations.Averages.Statement.inverse_intervals
#print axioms SliceOscillations.Averages.Statement.limiting_direction
#print axioms SliceOscillations.Averages.Statement.common
#print axioms SliceOscillations.Averages.Statement.maximal
#print axioms SliceOscillations.Averages.Statement.transfer

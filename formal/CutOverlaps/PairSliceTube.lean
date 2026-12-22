import CutOverlaps.GridTube

/-! The grid-to-ball estimate is valid for an arbitrary posterior
path measure. It uses bounded overlap, without stationarity of the
posterior and without a cut at the conditioning value. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Cells
theorem enlarged_law {A : Type*} [MeasurableSpace A] (P₀ : Measure (Path A)) [IsProbabilityMeasure P₀]
    (P : Cells (Path A)) (E : Set (Path A) → Set (Path A)) {C : ℝ}
    (sub : ∀ U, U ⊆ E U) (bound : (∑ U ∈ P.parts, P₀.real (E U)) ≤ C) :
    Moment P₀ (fun x => bits (P₀.real (P.atPoint x)) -
      bits (P₀.real (E (P.atPoint x)))) C := by
  let f := fun x => bits (P₀.real (E (P.atPoint x)))
  have quote : Quote P₀ P (trivialCells A) C f := by
    constructor
    · intro x y h
      unfold f
      rw [P.stable h.2]
    intro _
    refine ⟨fun U => P₀.real (E U),fun _ => measureReal_nonneg,bound,?_⟩
    intro y _ pos
    rw [pair_trivial] at pos
    exact (code_bits (pos.trans_le (measureReal_mono (sub _)))).le
  refine ⟨_,quote.known.integrable P₀,?_,?_⟩
  · simpa only [one_mul,integral_const,probReal_univ,one_smul] using
      quote.weighted (Known.const _ 1) (fun _ => zero_le_one)
  refine ae_of_all _ fun x => ?_
  rw [payoff,score,pair_trivial]
  simp [pointCost,trivialCells,bits,f]


end CutOverlaps.Cells

namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X]
    {f : A → Action X} (s : Presentation f K) (ν : Measure (Path A)) [IsProbabilityMeasure ν]

theorem tube_law_sum [Fintype K] [MeasurableSpace X] [BorelSpace X]
    (meas : Measurable s.point) (L : ℕ) :
    (∑ U ∈ (s.coding.cell 0 L).parts, ν.real (s.tube L U)) ≤ boxes K 1 := by
  apply mass_of_overlap
  · intro U _
    exact (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet.preimage meas
  intro x
  obtain ⟨V,card,_,seen⟩ := spatial_cells s.coding L 1 x
  refine ⟨V,card,?_⟩
  intro U hU hit
  obtain ⟨y,inU,close⟩ := mem_iUnion₂.mp (show s.point x ∈
    ⋃ y ∈ U, Metric.ball (s.point y) (period L) from hit)
  rw [←(s.coding.cell 0 L).eq_of_mem hU inU]
  apply seen
  intro i
  rw [Nat.cast_one,one_mul]
  exact (s.upper x y i).trans (Metric.mem_ball.mp close).le

theorem tube_law_price [Fintype K] [MeasurableSpace X] [BorelSpace X]
    (meas : Measurable s.point) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂ν, ∀ᶠ L : ℕ in atTop, bits (ν.real ((s.coding.cell 0 L).atPoint x)) -
      bits (ν.real (s.tube L ((s.coding.cell 0 L).atPoint x))) ≤ L*ε :=
  Moment.fixed he (fun L => enlarged_law ν _ _ (s.tube_self L) (s.tube_law_sum ν meas L))


end CutOverlaps.Phase.Presentation

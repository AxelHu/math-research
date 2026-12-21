import SliceCoarea

/-! Independent restatement of the comparison principle. The projection
constant may be infinite. The tests are quantified at strict thresholds. -/

noncomputable section

namespace SliceCoareaStatements

open SliceCoarea Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [HasBesicovitchCovering Y] [Countable ι] {P : Measure X} [IsFiniteMeasure P]
  [P.OuterRegular] {ν : Measure Y} [IsLocallyFiniteMeasure ν] [SFinite ν]
  {F : X → Y} {T : Cells X} {d : ℝ} {m : Y → Measure X}
  [∀ y, IsFiniteMeasure (m y)] [∀ y, (m y).OuterRegular]
  {B : ι → Set X} {M : ℝ≥0∞}

example (hd : 0 < d) (hM : 0 < M)
    (hf : Measurable F)
    (hker : ∀ A : Set X, MeasurableSet A → Measurable fun y => m y A)
    (hdis : ∀ A : Set X, MeasurableSet A → P A = ∫⁻ y, m y A ∂ν)
    (hs : ∀ᵐ y ∂ν, ∀ᵐ x ∂m y, F x = y)
    (G : CutData P ν F T d) (hc : ∀ i, IsCompact (B i))
    (hupper : ∀ K : ℝ≥0∞, M < K → K ≠ ∞ → ∀ᵐ y ∂ν, Nonempty (UpperTests (m y) d K))
    (hwindow : ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ →
      ∀ ε : ℝ, 0 < ε →
      ∃ a : ℝ≥0∞, 0 < a ∧ ∃ n, ∀ i ≥ n, ∃ j, B j ⊆ T.C i ∧ diam (B j) < ε ∧
        ∃ V : Set Y, MeasurableSet V ∧ ν V ≠ ∞ ∧
          a * P (T.C i) + ediam (B j) ^ d / K * ν V ≤ P (B j ∩ F ⁻¹' V)) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) = M⁻¹ • m y :=
  coarea_of_windows hd hM ⟨hf, hker, hdis, hs⟩ G hc hupper hwindow

/-- Zero cost case. No upper tests are needed. -/
example (hd : 0 < d) (L : FibreLaw P ν F m) (G : CutData P ν F T d)
    (hc : ∀ i, IsCompact (B i))
    (hwindow : ∀ K : ℝ≥0∞, 0 < K → K ≠ ∞ →
      ∀ ε : ℝ, 0 < ε → Windows P ν F B T d K ε) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) = 0 := by
  have hh := coarea_of_windows (M := ∞) hd ENNReal.zero_lt_top L G hc
    (fun K hK => (not_lt_of_ge le_top hK).elim) (by simpa using hwindow)
  simpa using hh

end SliceCoareaStatements

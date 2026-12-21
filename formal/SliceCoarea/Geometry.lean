import SliceCoarea.Cuts
import SliceCoarea.Coarea

/-! A version where the absolute continuity on each geometric fibre is
derived from metric and volume bounds on cuts. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

section Cells

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ Q : Measure X} [Q.OuterRegular]

theorem Cells.global_le (T : Cells X) (h : ∀ i, μ (T.C i) ≤ Q (T.C i)) : μ ≤ Q := by
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen Q]
  refine le_iInf₂ fun U hU => le_iInf fun ho => ?_
  let good := fun i => T.C i ⊆ U
  let I := firstHit T.C good
  have hcov : s ⊆ ⋃ i : I, T.C i := by
    refine Subset.trans ?_ (firstHit_cover T.ordered good)
    intro x hx
    obtain ⟨i, _, hxi, hsub⟩ := T.base U ho x (hU hx) 0
    exact ⟨i, hsub, hxi⟩
  have hdis : Pairwise fun i j : I => Disjoint (T.C i) (T.C j) :=
    firstHit_disjoint T.C good
  calc
    _ ≤ ∑' i : I, μ (T.C i) := (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' i : I, Q (T.C i) := ENNReal.tsum_le_tsum (fun i => h i)
    _ = Q (⋃ i : I, T.C i) :=
      (measure_iUnion hdis (fun i => T.meas i)).symm
    _ ≤ Q U := measure_mono (iUnion_subset (fun i => i.property.1))

end Cells

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [HasBesicovitchCovering Y] {P : Measure X} [IsFiniteMeasure P]
  {ν : Measure Y} [IsLocallyFiniteMeasure ν] [SFinite ν]
  {F : X → Y} {T : Cells X} {d : ℝ} {m : Y → Measure X}
  [∀ y, (m y).OuterRegular]

theorem CutData.ae_dominate (G : CutData P ν F T d) (L : FibreLaw P ν F m) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) ≤ G.K • m y := by
  filter_upwards [ae_all_iff.mpr (G.ae_cell L)] with y hy
  haveI : (G.K • m y).OuterRegular := Measure.OuterRegular.smul (m y) G.finite
  refine T.global_le fun i => ?_
  rw [Measure.restrict_apply (T.meas i)]
  exact hy i

variable {ι : Type*} [Countable ι] {B : ι → Set X} {M : ℝ≥0∞}
  [P.OuterRegular] [∀ y, IsFiniteMeasure (m y)]

/-- The coarea identity on typical geometric fibres given only the kernel,
cut geometry, source return tests and summable upper approximation tests.
Neither Hausdorff comparison on a fibre is required as a premise. -/
theorem coarea_of_cuts (hd : 0 < d) (hM : 0 < M)
    (L : FibreLaw P ν F m) (G : CutData P ν F T d) (hc : ∀ i, IsCompact (B i))
    (hupper : ∀ K : ℝ≥0∞, M < K → K ≠ ∞ → ∀ᵐ y ∂ν, Nonempty (UpperTests (m y) d K))
    (hreturn : ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ →
      ∀ ε : ℝ, 0 < ε → FrequentIn P T (hit F m B d K ε)) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) = M⁻¹ • m y := by
  refine coarea_of_tests hd hM L hc ?_ hupper hreturn
  filter_upwards [G.ae_dominate L] with y hy
  exact (Measure.absolutelyContinuous_of_le hy).trans Measure.smul_absolutelyContinuous

end SliceCoarea

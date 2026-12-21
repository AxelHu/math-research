import SliceCoarea.Geometry

/-! A return can be certified by the total source mass in an output window.
This condition is independent of the unknown conditional measures. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {P : Measure X} {ν : Measure Y} {F : X → Y}
  {m : Y → Measure X} {B : ι → Set X} {T : Cells X} {K : ℝ≥0∞} {d ε : ℝ}

/-- A fixed excess in mass over the threshold times the output volume.
Only source and output measures enter this condition. -/
def Windows (P : Measure X) (ν : Measure Y) (F : X → Y) (B : ι → Set X)
    (T : Cells X) (d : ℝ) (K : ℝ≥0∞) (ε : ℝ) : Prop :=
  ∃ a : ℝ≥0∞, 0 < a ∧ ∃ n, ∀ i ≥ n, ∃ j, B j ⊆ T.C i ∧ diam (B j) < ε ∧
    ∃ V : Set Y, MeasurableSet V ∧ ν V ≠ ∞ ∧
      a * P (T.C i) + ediam (B j) ^ d / K * ν V ≤ P (B j ∩ F ⁻¹' V)

theorem FibreLaw.frequent_of_windows (L : FibreLaw P ν F m)
    (hc : ∀ i, IsCompact (B i)) (hd : 0 < d) (hK : 0 < K) (hk : K ≠ ∞)
    (hw : Windows P ν F B T d K ε) :
    FrequentIn P T (hit F m B d K ε) := by
  obtain ⟨a, ha, n, hw⟩ := hw
  refine ⟨a, ha, n, ?_⟩
  intro i hi
  obtain ⟨j, hji, hjε, V, hV, hVf, hplus⟩ := hw i hi
  let R := {y | K * m y (B j) < ediam (B j) ^ d}
  have hR : MeasurableSet R := measurableSet_lt
    ((L.kernel _ (hc j).measurableSet).const_mul K) measurable_const
  have hfin : ediam (B j) ^ d / K * ν V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hd.le (hc j).isBounded.ediam_ne_top) hK.ne') hVf
  have hlow : P (B j ∩ F ⁻¹' (V ∩ R)) ≤ ediam (B j) ^ d / K * ν V := by
    rw [L.integral_on (hc j).measurableSet (hV.inter hR)]
    calc
      _ ≤ ∫⁻ _y in V ∩ R, ediam (B j) ^ d / K ∂ν := by
        refine setLIntegral_mono measurable_const ?_
        intro y hy
        apply le_of_lt
        rw [ENNReal.lt_div_iff_mul_lt (.inl hK.ne') (.inl hk), mul_comm]
        exact hy.2
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono inter_subset_left) _
  have hsub : B j ∩ F ⁻¹' V ⊆
      (T.C i ∩ hit F m B d K ε) ∪ (B j ∩ F ⁻¹' (V ∩ R)) := by
    intro x hx
    by_cases hr : F x ∈ R
    · exact Or.inr ⟨hx.1, hx.2, hr⟩
    · have hr' : ediam (B j) ^ d ≤ K * m (F x) (B j) := by
        apply le_of_not_gt
        exact hr
      exact Or.inl ⟨hji hx.1, j, hr', hx.1, hjε⟩
  exact ENNReal.le_of_add_le_add_right hfin
    (hplus.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl hlow))))

variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [HasBesicovitchCovering Y] [Countable ι] [IsFiniteMeasure P] [P.OuterRegular]
  [IsLocallyFiniteMeasure ν] [SFinite ν]
  [∀ y, IsFiniteMeasure (m y)] [∀ y, (m y).OuterRegular] {M : ℝ≥0∞}

/-- Coarea on typical fibres from a summable upper approximation and
unnormalized excess-mass windows in all sufficiently late source cells. -/
theorem coarea_of_windows (hd : 0 < d) (hM : 0 < M)
    (L : FibreLaw P ν F m) (G : CutData P ν F T d) (hc : ∀ i, IsCompact (B i))
    (hupper : ∀ K : ℝ≥0∞, M < K → K ≠ ∞ → ∀ᵐ y ∂ν, Nonempty (UpperTests (m y) d K))
    (hwindow : ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ →
      ∀ ε : ℝ, 0 < ε → Windows P ν F B T d K ε) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) = M⁻¹ • m y := by
  refine coarea_of_cuts hd hM L G hc hupper ?_
  intro K hK hk ε hε
  exact L.frequent_of_windows hc hd (lt_of_le_of_lt bot_le hK) hk
    (hwindow K hK hk ε hε)

end SliceCoarea

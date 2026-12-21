import SliceCoarea.Identity
import SliceCoarea.Upper
import SliceCoarea.Recurrence

/-! Assemble the source returns and the cylinder error estimates at a
countable set of thresholds, then identify measures on typical fibres. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem ae_all_above {a : ℝ≥0∞} {p : ℝ≥0∞ → Y → Prop}
    (hm : ∀ {s t}, s ≤ t → ∀ y, p s y → p t y)
    (h : ∀ t : ℝ≥0∞, a < t → t ≠ ∞ → ∀ᵐ y ∂ν, p t y) :
    ∀ᵐ y ∂ν, ∀ t : ℝ≥0∞, a < t → t ≠ ∞ → p t y := by
  by_cases ha : a = ∞
  · simp [ha]
  let r (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hall : ∀ᵐ y ∂ν, ∀ n : ℕ, p (a + r n) y := by
    apply ae_all_iff.mpr
    intro n
    have hrn : 0 < r n := ENNReal.ofReal_pos.mpr (by positivity)
    exact h _ (ENNReal.lt_add_right ha hrn.ne')
      (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩)
  have ht := hr.const_add a
  rw [add_zero] at ht
  filter_upwards [hall] with y hy
  intro t hlt _
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  exact hm hn.le y (hy n)

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Countable ι]
  {P : Measure X} [IsFiniteMeasure P] [P.OuterRegular]
  {F : X → Y} {m : Y → Measure X}
  [∀ y, IsFiniteMeasure (m y)] [∀ y, (m y).OuterRegular]
  {T : Cells X} {B : ι → Set X} {d : ℝ} {M : ℝ≥0∞}

/-- A conditional form of the coarea identity. The problem-specific input
consists of a fibre kernel, absolute continuity on the geometric fibre,
upper tests with summable charges, and positive fractions on source cells.
The threshold M may be infinite. -/
theorem coarea_of_tests [MeasurableSingletonClass Y]
    (hd : 0 < d) (hM : 0 < M)
    (L : FibreLaw P ν F m) (hc : ∀ i, IsCompact (B i))
    (hdom : ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) ≪ m y)
    (hupper : ∀ K : ℝ≥0∞, M < K → K ≠ ∞ → ∀ᵐ y ∂ν, Nonempty (UpperTests (m y) d K))
    (hreturn : ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ →
      ∀ ε : ℝ, 0 < ε → FrequentIn P T (hit F m B d K ε)) :
    ∀ᵐ y ∂ν, (μH[d]).restrict (F ⁻¹' {y}) = M⁻¹ • m y := by
  have hf : ∀ᵐ y ∂ν, ∀ K : ℝ≥0∞, M⁻¹ < K → K ≠ ∞ →
      ∀ᵐ x ∂m y, FineAt B (high (m y) B d K) x := by
    apply ae_all_above
    · intro s t hst y h
      filter_upwards [h] with x hx
      intro ε hε
      obtain ⟨i, hi, hxi, hdia⟩ := hx ε hε
      exact ⟨i, le_trans hi (mul_le_mul_left hst _), hxi, hdia⟩
    · exact fun K hK hk => L.ae_fine hc (hreturn K hK hk)
  have ha : ∀ᵐ y ∂ν, ∀ K : ℝ≥0∞, M < K → K ≠ ∞ →
      ∀ᵐ x ∂m y, ∃ r > 0, SmallAt (m y) d K r x := by
    apply ae_all_above
    · intro s t hst y h
      filter_upwards [h] with x hx
      obtain ⟨r, hr, hrx⟩ := hx
      exact ⟨r, hr, fun A hAx hAr => (hrx A hAx hAr).trans (mul_le_mul_left hst _)⟩
    · intro K hK hk
      filter_upwards [hupper K hK hk] with y hy
      exact hy.some.ae_small hd (hM.trans hK) hk
  filter_upwards [L.support, hdom, hf, ha] with y hs hdy hfy hay
  exact identity_of_density_tests hd hM (L.map_meas (measurableSet_singleton y))
    hs hdy hc hfy hay

end SliceCoarea

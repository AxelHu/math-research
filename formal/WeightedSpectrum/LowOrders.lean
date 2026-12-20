import WeightedSpectrum.Endpoint

/-! The left limit at one. The variational objectives themselves
need no smoothness at the threshold. -/

noncomputable section
namespace WeightedSpectrum

open Set Topology Filter

def price (q : ℝ) := q / (1 - q)

theorem price_limit : Tendsto price (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  let b := max 0 a
  have hb : 0 ≤ b := le_max_left _ _
  have hp : 0 < 1 + b := by positivity
  have h : b / (1 + b) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  filter_upwards [(eventually_gt_nhds h).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ))), self_mem_nhdsWithin] with q hq hq'
  have hq₁ : 0 < 1 - q := sub_pos.mpr (mem_Iio.mp hq')
  refine le_trans (show a ≤ b from le_max_right _ _) ?_
  exact ((lt_div_iff₀ hq₁).mpr (by linarith only [(div_lt_iff₀ hp).mp hq])).le

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}

/-- On events of positive frequency, changing the units from
letters to mean length changes both mixture weights together. -/
theorem normalized_mix {D Z L : E → ℝ} (hl : ∀ x ∈ K, 0 < L x)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y ∧
      Z (a • x + b • y) = a * Z x + b * Z y ∧
      L (a • x + b • y) = a * L x + b * L y)
    {x y w : E} (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ openSegment ℝ x y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      D w / L w = a * (D x / L x) + b * (D y / L y) ∧
      Z w / L w = a * (Z x / L x) + b * (Z y / L y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  obtain ⟨hD, hZ, hL⟩ := hm x hx y hy a b ha hb hab
  have h₁ := hl x hx
  have h₂ := hl y hy
  have hp : 0 < a * L x + b * L y := by positivity
  refine ⟨a * L x / (a * L x + b * L y), b * L y / (a * L x + b * L y),
    by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [← add_div, div_self hp.ne']
  · rw [hD, hL]
    field_simp
  · rw [hZ, hL]
    field_simp

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Both suprema agree on a full left neighborhood of order one.
This assertion is independent of the lower-order dichotomy. -/
theorem Rates.agree_near_one (p : Rates K) :
    ∀ᶠ q in 𝓝[<] (1 : ℝ),
      p.value (K.extremePoints ℝ) (price q) = p.value K (price q) ∧
        p.value K (price q) = min 1 (p.pressure (price q)) := by
  suffices h : ∀ᶠ c in atTop, p.value (K.extremePoints ℝ) c = p.value K c ∧
      p.value K c = min 1 (p.pressure c) from price_limit.eventually h
  rcases lt_or_ge p.endpoint 1 with h | h
  · filter_upwards [p.below_cap h] with c hc
    exact ⟨hc.1.trans hc.2.1.symm, hc.2.1.trans (min_eq_right hc.2.2.le).symm⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    obtain ⟨h₁, h₂⟩ := p.saturated h hc.le
    exact ⟨h₁.trans h₂.symm, h₂.trans (min_eq_left (h.trans (p.endpoint_le hc))).symm⟩

theorem Rates.left_limit (p : Rates K) :
    Tendsto (fun q => p.value (K.extremePoints ℝ) (price q)) (𝓝[<] 1)
      (𝓝 (min 1 p.endpoint)) :=
  p.value_limit.comp price_limit

end WeightedSpectrum

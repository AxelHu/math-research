import SharpCritical.Tubes

/-! Logically the lower regularity of the source is used once. Small image
volume on each ball, divided by the source mass of that ball, forces reverse
absolute continuity on the original compact piece. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

section Cover

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]
  {P : Measure X} [IsFiniteMeasure P] [P.OuterRegular]
  {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
  {K : Set X} {F : X → Y}

/-- Only arbitrarily small admissible balls are needed. -/
theorem reverse_ac_of_balls {C : ℝ≥0∞} (hC : 0 < C) (hfin : C ≠ ∞) (hF : Measurable F)
    (hball : ∀ x ∈ K, ∃ᶠ h in 𝓝[>] (0 : ℝ),
      m (F '' (K ∩ closedBall x h)) ≤ C * P (closedBall x h)) :
    m.restrict (F '' K) ≪ (P.restrict K).map F := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hnull
  rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA)] at hnull
  rw [Measure.restrict_apply hA, ← image_preimage_inter]
  let S := F ⁻¹' A ∩ K
  let u : X → Set ℝ :=
    fun x => {h | m (F '' (K ∩ closedBall x h)) ≤ C * P (closedBall x h)}
  have hrad : ∀ x ∈ S, ∀ δ > 0, (u x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    have hright : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    exact ((hball x hx.2).and_eventually
      (hright.and ((gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  refine le_antisymm ?_ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hep : (ε : ℝ≥0∞) / C ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hfin).ne'
  obtain ⟨t, r, ht, _, hu, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le P hep u S hrad
  have himg : F '' S ⊆ ⋃ x ∈ t, F '' (K ∩ closedBall x (r x)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.mp (hcover hz)
    exact mem_iUnion₂.mpr ⟨x, hx, mem_image_of_mem F ⟨hz.2, hxz⟩⟩
  calc
    m (F '' S) ≤ ∑' x : t, m (F '' (K ∩ closedBall (x : X) (r x))) :=
      (measure_mono himg).trans (measure_biUnion_le m ht _)
    _ ≤ ∑' x : t, C * P (closedBall (x : X) (r x)) :=
      ENNReal.tsum_le_tsum (fun x => hu x x.2)
    _ ≤ C * (P S + (ε : ℝ≥0∞) / C) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hsum C
    _ = 0 + (ε : ℝ≥0∞) := by
      rw [show P S = 0 from hnull, zero_add, ENNReal.mul_div_cancel hC.ne' hfin, zero_add]

end Cover

variable {X U : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup U] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]
  {P : Measure X} [IsFiniteMeasure P] [P.OuterRegular]
  {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
  {m : Measure Y} [IsFiniteMeasureOnCompacts m]
  {K : Set X} {F : X → Y} {L : X → U} {D c V₀ L₁ : ℝ} {r : ℕ}

/-- A lower mass bound on the source and a horizontal strip estimate suffice
for the reverse absolute continuity used in the density point selection. -/
theorem horizontal_reverse_ac (hK : IsCompact K) (hF : Measurable F)
    (hc : ContinuousOn F K)
    (hhor : HorizontalBound m K F L V₀ D r) (hv : 0 < V₀)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, dist (L z) (L x) ≤ L₁ * dist z x) (hl : 0 < L₁)
    (hlo : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ D ≤ P.real (closedBall x h))
    (hp : 0 < c) :
    m.restrict (F '' K) ≪ (P.restrict K).map F := by
  have hpos : 0 < V₀ * L₁ ^ r / c := by positivity
  apply reverse_ac_of_balls (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top hF
  intro x hx
  apply Eventually.frequently
  filter_upwards [hlo x hx, hhor x hx] with h hlow hcap
  have hcomp := hK.inter_right (isClosed_closedBall (x := x) (ε := h))
  have hs : K ∩ closedBall x h ⊆ L ⁻¹' closedBall (L x) (L₁ * h) := by
    intro z hz
    exact mem_closedBall.mpr ((hlip x hx z hz.1).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) hl.le))
  have hbd := hcap _ hcomp inter_subset_left inter_subset_right L₁ hl (L x) hs
  have hm : m.real (F '' (K ∩ closedBall x h)) ≤
      (V₀ * L₁ ^ r / c) * P.real (closedBall x h) := by
    refine hbd.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    calc
      V₀ * L₁ ^ r * h ^ D * c = (V₀ * L₁ ^ r) * (c * h ^ D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hi := (hcomp.image_of_continuousOn (hc.mono inter_subset_left)).measure_lt_top (μ := m)
  have hbound := ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_mul hpos.le, measureReal_def, ENNReal.ofReal_toReal hi.ne,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hbound
  exact hbound

end SharpCritical

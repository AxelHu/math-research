import SliceCoarea.Differentiation

/-! Cover one geometric fibre along the source cuts. Comparing each cell
with an output ball gives absolute continuity against the conditional
measure, even when the fibre contains points outside the kernel support. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MeasurableSpace Y]

/-- On a conformal source use a cut of scale h, output radius O(h), and
masses bounded below by a constant times h^(d+r). The last inequality
then follows from the upper r-volume estimate on the target ball. -/
structure CutData (P : Measure X) (ν : Measure Y) (F : X → Y) (T : Cells X) (d : ℝ) where
  cut : ℕ → Set ℕ
  cover : ∀ n x, ∃ j ∈ cut n, x ∈ T.C j
  disjoint : ∀ n, (cut n).PairwiseDisjoint T.C
  late : ∀ i, ∀ᶠ n in atTop, ∀ j ∈ cut n, i < j
  h : ℕ → ℝ≥0∞
  hlim : Tendsto h atTop (𝓝 0)
  small : ∀ n j, j ∈ cut n → ediam (T.C j) ≤ h n
  r : ℕ → ℝ
  rlim : Tendsto r atTop (𝓝[>] 0)
  volume : ∀ n y, 0 < ν (closedBall y (r n)) ∧ ν (closedBall y (r n)) ≠ ∞
  image : ∀ n j, j ∈ cut n → ∀ x ∈ T.C j, ∀ z ∈ T.C j, dist (F z) (F x) ≤ r n
  K : ℝ≥0∞
  finite : K ≠ ∞
  size : ∀ n j, j ∈ cut n → ∀ x ∈ T.C j,
    ediam (T.C j) ^ d * ν (closedBall (F x) (r n)) ≤ K * P (T.C j)

variable {P : Measure X} {ν : Measure Y} {F : X → Y} {T : Cells X} {d : ℝ}
  {m : Y → Measure X}

def CutData.active (G : CutData P ν F T d) (i : ℕ) (y : Y) (n : ℕ) : Set ℕ :=
  {j ∈ G.cut n | ∃ x ∈ T.C j, x ∈ T.C i ∧ F x = y}

theorem CutData.cost_bound (G : CutData P ν F T d) (i : ℕ) (y : Y) :
    ∀ᶠ n in atTop, ∑' j : G.active i y n, ediam (T.C j) ^ d ≤
      G.K * (P (T.C i ∩ F ⁻¹' closedBall y (G.r n)) / ν (closedBall y (G.r n))) := by
  filter_upwards [G.late i] with n hn
  let A := G.active i y n
  have hp : Pairwise fun j l : A => Disjoint (T.C j) (T.C l) := by
    intro j l hne
    exact G.disjoint n j.property.1 l.property.1 (fun h => hne (Subtype.ext h))
  have hsub : (⋃ j : A, T.C j) ⊆ T.C i ∩ F ⁻¹' closedBall y (G.r n) := by
    intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
    obtain ⟨x, hx, hxi, hxy⟩ := j.property.2
    have hint : ¬Disjoint (T.C i) (T.C j) :=
      fun h => Set.disjoint_left.mp h hxi hx
    refine ⟨T.ordered i j (hn j j.property.1) hint hzj, mem_closedBall.mpr ?_⟩
    change dist (F z) y ≤ G.r n
    rw [← hxy]
    exact G.image n j j.property.1 x hx z hzj
  have hv := G.volume n y
  rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hv.1.ne') (.inl hv.2)]
  calc
    _ = ∑' j : A, ediam (T.C j) ^ d * ν (closedBall y (G.r n)) :=
      ENNReal.tsum_mul_right.symm
    _ ≤ ∑' j : A, G.K * P (T.C j) := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      obtain ⟨x, hx, _, hxy⟩ := j.property.2
      rw [← hxy]
      exact G.size n j j.property.1 x hx
    _ = G.K * P (⋃ j : A, T.C j) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hp (fun j => T.meas j)]
    _ ≤ _ := mul_le_mul_right (measure_mono hsub) _

variable [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y]
  [HasBesicovitchCovering Y] [IsFiniteMeasure P]
  [IsLocallyFiniteMeasure ν] [SFinite ν]

theorem CutData.ae_cell (G : CutData P ν F T d) (L : FibreLaw P ν F m) (i : ℕ) :
    ∀ᵐ y ∂ν, μH[d] (T.C i ∩ F ⁻¹' {y}) ≤ G.K * m y (T.C i) := by
  filter_upwards [L.ae_volume_ratio (T.meas i) G.rlim] with y hy
  have hcov : ∀ n, T.C i ∩ F ⁻¹' {y} ⊆ ⋃ j : G.active i y n, T.C j := by
    intro n x hx
    obtain ⟨j, hj, hxj⟩ := G.cover n x
    exact mem_iUnion.mpr ⟨⟨j, hj, x, hxj, hx.1, hx.2⟩, hxj⟩
  refine (Measure.hausdorffMeasure_le_liminf_tsum
    (ι := fun n => ↑(G.active i y n)) d _ G.h G.hlim (fun _ j => T.C j)
    (.of_forall fun n j => G.small n j j.property.1) (.of_forall hcov)).trans ?_
  have hlim := (ENNReal.continuous_const_mul G.finite).continuousAt.tendsto.comp hy
  exact (liminf_le_liminf (G.cost_bound i y)).trans hlim.liminf_eq.le

end SliceCoarea

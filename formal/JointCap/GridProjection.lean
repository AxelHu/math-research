import JointCap.GridAtoms
import JointCap.GridLaw

/-! The actual pushforward and the grid law of stopped centers have an
entropy difference bounded independently of the order and the scale. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {B V Y : Type*} {ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem entropyGap_uniform (B : Type*) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ m t : B → ℝ, EntropyGap m t C →
      (∀ q : ℝ, 0 ≤ q → |lawRenyi m q / n - lawRenyi t q / n| < ε) ∧
      |lawMinEntropy m / n - lawMinEntropy t / n| < ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (entropyGap_rate C).eventually (gt_mem_nhds hε)]
    with n hn hC m t h
  obtain ⟨hf, hi⟩ := h.normalized hn
  exact ⟨fun q hq => lt_of_le_of_lt (hf q hq) hC, lt_of_le_of_lt hi hC⟩

variable {a : Family V} {K : Set (V →L[ℝ] Y)} {Q : V →L[ℝ] Y}
  {c n R M : ℝ}

theorem EntropyGap.grid {m : B → ℝ} {k : a.I → B} {C : ℝ}
    (h : EntropyGap m (gridMass a k) C) (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1) :
    (∀ q : ℝ, 0 ≤ q → |lawRenyi m q - gridRenyi a k q| ≤ C) ∧
    (∃ j, (∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) ∧
      |lawMinEntropy m - -log (gridMass a k (k j))| ≤ C) := by
  obtain ⟨j, hj⟩ := grid_peak_exists k htotal
  refine ⟨fun q hq => ?_, j, hj, ?_⟩
  · rw [← grid_lawRenyi hp k]
    exact h.finite q hq
  · rw [← grid_lawMinEntropy hp hj]
    exact h.peak

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
  [Fintype ι] {φ : Y → EuclideanSpace ℝ ι}

theorem centerCube_gap (ha : a.Valid μ K) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (ht : ∀ i, n ≤ a.duration i) (hM : ‖Q‖ ≤ M)
    (hφ : Isometry φ) (hc : 0 < c) (o : ι → ℝ) :
    EntropyGap (cellProbability μ (cubeLabel c n o ∘ φ ∘ Q))
      (gridMass a (centerCube a Q φ c n o)) (log (cubeNeighborCount (Fintype.card ι) c (M * R))) := by
  obtain ⟨_, h⟩ := centerCube_coupling ha hx ht hM hφ hc o
  obtain ⟨b, u, w, hp, htotal, hu, hw, hN⟩ := h.realize ha.total
  rw [← hu, ← hw]
  exact cubeCoupling_gap hp htotal hN

variable [MeasurableSpace Y] [BorelSpace Y]

theorem projectionCube_gap (ha : a.Valid μ K) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (ht : ∀ i, n ≤ a.duration i) (hM : ‖Q‖ ≤ M)
    (hφ : Isometry φ) (hc : 0 < c) (o : ι → ℝ) :
    EntropyGap (cellProbability (μ.map Q) (cubeLabel c n o ∘ φ))
      (gridMass a (centerCube a Q φ c n o)) (log (cubeNeighborCount (Fintype.card ι) c (M * R))) := by
  rw [cellProbability_map (f := cubeLabel c n o ∘ φ) μ Q.continuous.measurable (measurable_cube_fiber hφ.continuous hc n o)]
  exact centerCube_gap ha hx ht hM hφ hc o

theorem projectionCube_all_orders (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (ht : ∀ i, n ≤ a.duration i) (hM : ‖Q‖ ≤ M)
    (hφ : Isometry φ) (hc : 0 < c) (o : ι → ℝ) :
    let m := cellProbability (μ.map Q) (cubeLabel c n o ∘ φ)
    let k := centerCube a Q φ c n o
    let C := log (cubeNeighborCount (Fintype.card ι) c (M * R))
    (∀ q : ℝ, 0 ≤ q → |lawRenyi m q - gridRenyi a k q| ≤ C) ∧
    (∃ j, (∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) ∧
      |lawMinEntropy m - -log (gridMass a k (k j))| ≤ C) :=
  (projectionCube_gap ha hx ht hM hφ hc o).grid hp ha.total

end JointCap

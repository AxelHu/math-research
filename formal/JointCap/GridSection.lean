import JointCap.GridAllOrders
import JointCap.GridProjection

/-! Grid comparison for actual stopped families in finite-dimensional
real inner product spaces. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] E)}
  {R M r H n : ℝ} {a : Family V}

/-- The actual histogram of a pushforward under a translated orthogonal grid. -/
def orthoHistogram (μ : Measure V) (P : V →L[ℝ] E)
    (n : ℝ) (o : Fin (Module.finrank ℝ E) → ℝ) :=
  cellProbability (μ.map P)
    (cubeLabel (cubeSide (Module.finrank ℝ E)) n o ∘ (stdOrthonormalBasis ℝ E).repr)

def cubeGapBound (d : ℕ) (R M : ℝ) : ℝ :=
  log (cubeNeighborCount d (cubeSide d) (M * R))

/-- One stopping family works for every projection, translation and order.
Both constants depend only on the dimension, carrier radius and operator bound. -/
theorem stopped_grid_comparison (ha : a.Valid μ K)
    (hp : ∀ i, 0 < a.p i) (hr : 0 < r) (hlo : ∀ i, r ≤ a.duration i)
    (hhi : ∀ i, a.duration i ≤ H) (hR : 0 ≤ R) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hM : ∀ P ∈ K, ‖P‖ ≤ M) (hn : 0 < n) :
    ∃ b : Family V, Family.First a n b ∧
      ∀ P ∈ K, ∀ o : Fin (Module.finrank ℝ E) → ℝ,
        let d := Module.finrank ℝ E
        let k := orthoCube b P n o
        GridWindows b P R n (n + H) k (cubeBudget d (cubeSide d) R M) ∧
          EntropyGap (orthoHistogram μ P n o) (gridMass b k) (cubeGapBound d R M) := by
  obtain ⟨b, hs, hw⟩ := stopped_orthoCube_all_orders ha hp hr hlo hhi hR hM hn
  obtain ⟨i, _⟩ := Finset.nonempty_of_sum_ne_zero (ha.total.trans_ne one_ne_zero)
  have hH := hr.trans_le ((hlo i).trans (hhi i))
  have ht := hs.duration hhi (by linarith only [hH, hn])
  refine ⟨b, hs, fun P hP o => ⟨hw P hP o, ?_⟩⟩
  have hg := projectionCube_gap (hs.valid ha) hx (fun j => (ht j).1) (hM P hP)
    (stdOrthonormalBasis ℝ E).repr.isometry (cubeSide_pos (Module.finrank ℝ E)) o
  rw [Fintype.card_fin] at hg
  exact hg

theorem stopped_grid_uniform (ha : a.Valid μ K)
    (hp : ∀ i, 0 < a.p i) (hr : 0 < r) (hlo : ∀ i, r ≤ a.duration i)
    (hhi : ∀ i, a.duration i ≤ H) (hR : 0 ≤ R) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hM : ∀ P ∈ K, ‖P‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∃ b : Family V, Family.First a n b ∧
      ∀ P ∈ K, ∀ o : Fin (Module.finrank ℝ E) → ℝ,
        let m := orthoHistogram μ P n o
        let k := orthoCube b P n o
        (∀ q : ℝ, 0 ≤ q → |lawRenyi m q / n - gridRenyi b k q / n| < ε) ∧
          |lawMinEntropy m / n - lawMinEntropy (gridMass b k) / n| < ε := by
  have hu := entropyGap_uniform (Fin (Module.finrank ℝ E) → ℤ)
    (cubeGapBound (Module.finrank ℝ E) R M) hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu] with n hn hrate
  obtain ⟨b, hs, hcmp⟩ := stopped_grid_comparison ha hp hr hlo hhi hR hx hM hn
  refine ⟨b, hs, fun P hP o => ?_⟩
  obtain ⟨hf, hi⟩ := hrate _ _ (hcmp P hP o).2
  refine ⟨fun q hq => ?_, hi⟩
  rw [← grid_lawRenyi (hs.pos hp)]
  exact hf q hq

end JointCap

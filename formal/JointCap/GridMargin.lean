import JointCap.GridStrong

/-! Pointwise strict upper gaps imply a common improvement in the exponent.
We first pay for a bounded change of label on a fixed, late stopping family. -/

noncomputable section

open MeasureTheory Real Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y} {a : Family V}
  {R H M q v w : ℝ}

theorem GridGaps.lower {B : Type*} (hg : GridGaps a K R H q v B)
    (hH : 0 ≤ H) (hle : w ≤ v) : GridGaps a K R H q w B := by
  intro P hP
  obtain ⟨n, hn, b, hb, k, J, hJ, hc, he⟩ := hg P hP
  have ht := add_nonneg (zero_le_one.trans hn) hH
  exact ⟨n, hn, b, hb, k, J, hJ, hc, lt_of_le_of_lt
    (add_le_add_left (mul_le_mul_of_nonneg_right hle ht) _) he⟩

theorem nearby_centers {ι : Type} [Fintype ι] (b : Family V) (P : V →L[ℝ] Y)
    (L : Y →L[ℝ] EuclideanSpace ℝ ι) (n : ℝ) :
    ∀ᶠ Q : V →L[ℝ] Y in 𝓝 P, ∀ i,
      dist (L (Q (b.b i))) (L (P (b.b i))) ≤ 1 * exp (-n) := by
  rw [eventually_all]
  intro i
  have hc : ContinuousAt (fun Q : V →L[ℝ] Y => L (Q (b.b i))) P := by fun_prop
  have he := hc.eventually (Metric.ball_mem_nhds _ (exp_pos (-n)))
  filter_upwards [he] with Q hQ
  rw [one_mul]
  exact (Metric.mem_ball.mp hQ).le

variable [FiniteDimensional ℝ Y] [MeasurableSpace V] [MeasurableSpace Y] {μ : Measure V}

theorem gridGaps_near [BorelSpace V] (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hs : ∀ n, 0 < n → ChartComparison a μ K (targetChart Y)
      (cubeSide (Module.finrank ℝ Y)) R H M n)
    (hH : 0 ≤ H) (hP : P ∈ K) (hq : 0 ≤ q)
    (hd : (v : EReal) < gridUpperDimension μ P q) :
    ∃ S ∈ 𝓝[K] P, ∃ w > v, GridGaps a S R H q w (Fin (Module.finrank ℝ Y) → ℤ) := by
  let d := Module.finrank ℝ Y
  let L := targetChart Y
  let c := cubeSide d
  let J := chartBudget L c R M
  let A := log (cubeNeighborCount (Fintype.card (Fin d)) c 1)
  obtain ⟨n, hn, hn', b, hb, hw, hg⟩ := projected_grid_surplus hp hs hP hq hd A 1
  let k := fun Q : V →L[ℝ] Y => centerCube b Q L c n 0
  change v * (n + H) + log J + A < gridRenyi b (k P) q at hg
  have ht := add_pos_of_pos_of_nonneg hn' hH
  have hu : v < (gridRenyi b (k P) q - log J - A) / (n + H) :=
    (lt_div_iff₀ ht).mpr (by linarith only [hg])
  obtain ⟨w, hvw, hwi⟩ := exists_between hu
  have hmargin := (lt_div_iff₀ ht).mp hwi
  let S := {Q : V →L[ℝ] Y | ∀ i, dist (L (Q (b.b i))) (L (P (b.b i))) ≤ 1 * exp (-n)}
  have hS : S ∈ 𝓝 P := nearby_centers b P L n
  refine ⟨K ∩ S, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hS), w, hvw, ?_⟩
  intro Q hQ
  have hneigh : ∀ i, k Q i ∈ cubeNeighbors c 1 (k P i) :=
    fun i => cubeNeighbors_mem (cubeSide_pos d) 0 (hQ.2 i)
  have hl := (cubeCoupling_entropy (hb.pos hp) (hb.valid ha).total hneigh).1 q hq
  change |gridRenyi b (k Q) q - gridRenyi b (k P) q| ≤ A at hl
  exact ⟨n, hn, b, hb, k Q, J, (hw Q hQ.1).pos, (hw Q hQ.1).bound,
    by linarith only [hmargin, (abs_le.mp hl).1]⟩

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ] {X : Set V}

/-- The common strict surplus is obtained after compactness. -/
theorem gridGaps_gain (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ R H w : ℝ, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧ 0 ≤ H ∧ (∀ i, a.duration i ≤ H) ∧
      v < w ∧ GridGaps a K R H q w (Fin (Module.finrank ℝ Y) → ℤ) := by
  obtain ⟨R, H, M, hR, hx, hH, _, hs⟩ := normed_grid_comparison ha hp ht hK hne hX hμ
  obtain ⟨j, hj⟩ := hH.1
  have hH₀ := (ht j).le.trans_eq hj
  let B := Fin (Module.finrank ℝ Y) → ℤ
  have hu : ∃ w > v, GridGaps a K R H q w B := by
    refine hK.induction_on (p := fun S => ∃ w > v, GridGaps a S R H q w B) ?_ ?_ ?_ ?_
    · exact ⟨v + 1, lt_add_one v, fun _ h => False.elim h⟩
    · rintro S T hsub ⟨w, hw, hw'⟩
      exact ⟨w, hw, fun P hP => hw' P (hsub hP)⟩
    · rintro S T ⟨w, hw, hw'⟩ ⟨z, hz, hz'⟩
      refine ⟨min w z, lt_min hw hz, ?_⟩
      intro P hP
      rcases hP with hP | hP
      · exact hw'.lower hH₀ (min_le_left _ _) P hP
      · exact hz'.lower hH₀ (min_le_right _ _) P hP
    · intro P hP
      exact gridGaps_near ha hp hs hH₀ hP hq (hd P hP)
  obtain ⟨w, hw, hw'⟩ := hu
  exact ⟨R, H, w, hR, hx, hH₀, fun i => hH.2 ⟨i, rfl⟩, hw, hw'⟩

theorem upper_grid_strong_gain (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 < q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ C > 0, Strong μ K X δ q w C := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ (zero_le_one.trans hq.le) hd
  exact ⟨w, hw, grid_strong ha hp hx hX.isClosed.measurableSet hμ hb hH₀ hH hK hq
    (hv.trans hw.le) hg⟩

theorem upper_shannon_strong_gain (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P 1) :
    ∃ w > v, ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, Strong μ K X δ (1 + α) w C := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ zero_le_one hd
  exact ⟨w, hw, shannon_strong ha hp hx hX.isClosed.measurableSet hμ hb hH₀ hH hK
    (hv.trans hw.le) hg⟩

end JointCap

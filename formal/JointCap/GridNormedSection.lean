import JointCap.GridNormed

/-! The grid lemma in the general real normed setting. A single linear
coordinate system is used for all projections and times. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} {ι : Type} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace V] [MeasurableSpace Y]
  {R n M c r H : ℝ} {a : Family V} {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {L : Y →L[ℝ] EuclideanSpace ℝ ι}

def ChartComparison (a : Family V) (μ : Measure V) (K : Set (V →L[ℝ] Y))
    (L : Y →L[ℝ] EuclideanSpace ℝ ι) (c R H M n : ℝ) : Prop :=
  ∃ b : Family V, Family.First a n b ∧
    ∀ P ∈ K, ∀ o : ι → ℝ,
      let k := centerCube b P L c n o
      GridWindows b P R n (n + H) k (chartBudget L c R M) ∧
      EntropyGap (cellProbability (μ.map P) (cubeLabel c n o ∘ L)) (gridMass b k)
        (log (cubeNeighborCount (Fintype.card ι) c (‖L‖ * M * R)))

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem stopped_chart_comparison (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hr : 0 < r) (hlo : ∀ i, r ≤ a.duration i) (hhi : ∀ i, a.duration i ≤ H)
    (hR : 0 ≤ R) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hM : ∀ P ∈ K, ‖P‖ ≤ M)
    (hL : ∀ y, ‖y‖ ≤ ‖L y‖) (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1)
    (hn : 0 < n) : ChartComparison a μ K L c R H M n := by
  obtain ⟨i, _⟩ := Finset.nonempty_of_sum_ne_zero (ha.total.trans_ne one_ne_zero)
  have hH := hr.trans_le ((hlo i).trans (hhi i))
  obtain ⟨b, hs⟩ := Family.first_exists hr hlo n
  have ht := hs.duration hhi (by linarith only [hH, hn])
  have hb := hs.valid ha
  refine ⟨b, hs, fun P hP o => ?_⟩
  exact ⟨gridWindows_of_geometry (hs.pos hp) hb.total hn (add_pos hn hH) ht
    (chart_grid_geometry b hL hc hd hR (hM P hP) n o),
    chart_grid_gap hb hx (fun j => (ht j).1) (hM P hP) L hc o⟩

theorem normed_grid_comparison [FiniteDimensional ℝ Y] {X : Set V}
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hx : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ R H M : ℝ, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧
      IsGreatest ((fun P : V →L[ℝ] Y => ‖P‖) '' K) M ∧
      ∀ n : ℝ, 0 < n →
        ChartComparison a μ K (targetChart Y) (cubeSide (Module.finrank ℝ Y)) R H M n := by
  have hi := Finset.nonempty_of_sum_ne_zero (ha.total.trans_ne one_ne_zero)
  obtain ⟨i, _, hlo⟩ := Finset.exists_min_image Finset.univ a.duration hi
  obtain ⟨j, _, hhi⟩ := Finset.exists_max_image Finset.univ a.duration hi
  obtain ⟨P, hP, hM⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  obtain ⟨z, _, hz⟩ := hX.exists_isMaxOn hx.exists continuous_norm.continuousOn
  let R := max 1 ‖z‖
  have hR : 1 ≤ R := le_max_left _ _
  have hb : ∀ x ∈ X, ‖x‖ ≤ R := fun _ hx' => (hz hx').trans (le_max_right _ _)
  have hu : ∀ Q ∈ K, ‖Q‖ ≤ ‖P‖ := fun _ hQ => hM hQ
  refine ⟨R, a.duration j, ‖P‖, hR, hb, ⟨⟨j, rfl⟩, ?_⟩, ⟨⟨P, hP, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact hhi l (Finset.mem_univ l)
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hu Q hQ
  · intro n hn
    exact stopped_chart_comparison ha hp (ht i) (fun l => hlo l (Finset.mem_univ l))
      (fun l => hhi l (Finset.mem_univ l)) (zero_le_one.trans hR)
      (hx.mono fun x hx' => hb x hx') hu targetChart_le (cubeSide_pos _)
      (by rw [Fintype.card_fin]; exact cubeSide_sq _) hn

omit [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ] in
theorem chart_uniform (hp : ∀ i, 0 < a.p i)
    (hs : ∀ n, 0 < n → ChartComparison a μ K L c R H M n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∃ b : Family V, Family.First a n b ∧
      ∀ P ∈ K, ∀ o : ι → ℝ,
        let m := cellProbability (μ.map P) (cubeLabel c n o ∘ L)
        let k := centerCube b P L c n o
        (∀ q : ℝ, 0 ≤ q → |lawRenyi m q / n - gridRenyi b k q / n| < ε) ∧
          |lawMinEntropy m / n - lawMinEntropy (gridMass b k) / n| < ε := by
  have hu := entropyGap_uniform (ι → ℤ)
    (log (cubeNeighborCount (Fintype.card ι) c (‖L‖ * M * R))) hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu] with n hn hrate
  obtain ⟨b, hstop, hcmp⟩ := hs n hn
  refine ⟨b, hstop, fun P hP o => ?_⟩
  obtain ⟨hf, hi⟩ := hrate _ _ (hcmp P hP o).2
  refine ⟨fun q hq => ?_, hi⟩
  rw [← grid_lawRenyi (hstop.pos hp)]
  exact hf q hq

end JointCap

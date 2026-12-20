import RankTwoDynamics.TieLimits

/-! Exact leading constants for a multiple maximum. We identify
the full remaining crossing tail using the terminal internal mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

theorem scaled_ratio {T p : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)*T n) atTop (𝓝 c))
    (hp : Tendsto (fun n : ℕ => (n:ℝ)^2*p n) atTop (𝓝 c)) :
    Tendsto (fun n => T n^2/p n) atTop (𝓝 c) := by
  have hh := (ht.pow 2).div hp hc.ne'
  rw [show c^2/c = c by rw [sq, mul_div_cancel_right₀ _ hc.ne']] at hh
  refine hh.congr' ((eventually_ge_atTop 1).mono ?_)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  dsimp only [Pi.div_apply]
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hn')]

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem tail_from_limit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {A : ℝ} (hr : Tendsto (fun n => internal D (op.iterate μ n)) atTop (𝓝 A)) (n : ℕ) :
    op.remaining μ n = internal D (op.iterate μ n) - A := by
  obtain ⟨ν, s, hν, _⟩ := D.variation_limit op μ hd
  have he (i : ℕ) :
      op.remaining μ i + internal D ν = internal D (op.iterate μ i) := by
    linarith only [internal_limit op μ D hd h hν i]
  have ht := (hν.rate.add_const (internal D ν)).congr' (Eventually.of_forall he)
  rw [zero_add] at ht
  rw [← tendsto_nhds_unique ht hr]
  exact (internal_limit op μ D hd h hν n).symm

variable {S : Finset X} {a η : ℝ}

theorem multiple_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) (n : ℕ) :
    op.remaining μ n = internal D (op.iterate μ n) := by
  have hm' : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card from hm)
  have hr := ((leader_evolution μ D op hd h hl).vanish hm').2
  simpa only [sub_zero] using tail_from_limit μ D op hd h hr n

theorem multiple_uniform (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) (n : ℕ) :
    let m := (S.card : ℝ)
    let p := op.crossingProbability μ n
    let r := internal D (op.iterate μ n)
    op.crossingProbability μ (n+1) ≤ p * (1 - Real.sqrt (tieCoeff m*p))^2 ∧
    op.remaining μ n^2 + r * (r - m*leading μ D op a n)/(m-1) ≤ p/tieCoeff m := by
  have hm' : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card from hm)
  have hh := leaders_iterate μ D op hd h hl n
  have he : op.crossingProbability μ (n+1) = prob (op.uncross (op.iterate μ n)) := by
    rw [show op.crossingProbability μ (n+1) = prob (op.iterate μ (n+1)) by rfl,
      op.iterate_succ]
  rw [he, multiple_tail μ D op hd h hl hm n]
  exact ⟨leader_step_bound _ D op hd h hh hm', (leader_sharp _ D op hd h hh hm').2⟩

theorem multiple_limits (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) :
    let m := (S.card : ℝ)
    Tendsto (fun n : ℕ => (n:ℝ)*op.remaining μ n) atTop (𝓝 (m/(m-1))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2*op.crossingProbability μ n) atTop (𝓝 (m/(m-1))) ∧
    Tendsto (fun n => op.remaining μ n^2/op.crossingProbability μ n) atTop (𝓝 (m/(m-1))) := by
  have hm' : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card from hm)
  have hc : 0 < (S.card:ℝ)/(S.card-1) :=
    div_pos (lt_trans zero_lt_one hm') (sub_pos.mpr hm')
  have he := leader_evolution μ D op hd h hl
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*op.remaining μ n) atTop
      (𝓝 ((S.card:ℝ)/(S.card-1))) := by
    simp_rw [multiple_tail μ D op hd h hl hm]
    exact (he.scaled hm').2
  have hp := he.scaled_cross hm'
  exact ⟨ht, hp, scaled_ratio hc ht hp⟩

end LinearRate.RankTwo

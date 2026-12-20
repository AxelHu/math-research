import RankTwoDynamics.TieOrbit

/-! A diffuse internal law has logistic evolution, including
immediate absorption when it has total mass one. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

def Diffuse : Prop := ∀ x ∈ interiorSet D, point μ x = 0

include op in
theorem diffuse_prob (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) : prob μ = internal D μ ^ 2 := by
  have he (x : X) : degree μ Set.univ x = bit (interiorSet D) x * internal D μ := by
    by_cases hh : x ∈ interiorSet D
    · rw [degree_eq D op μ hd h hh, hx x hh, sub_zero, bit, Set.indicator_of_mem hh, one_mul]
    rw [degree_zero D μ h hh, bit, Set.indicator_of_notMem hh, zero_mul]
  rw [← degree_mean μ (D.measurable_crossings op hd)]
  simp_rw [he]
  rw [integral_mul_const, bit_mass (interior_measurable D hd), sq]
  rfl

theorem diffuse_iterate (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) (n : ℕ) : Diffuse (op.iterate μ n) D := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro x hh
    rw [op.iterate_succ, point_step _ D op hd h hh, ih x hh, zero_mul]

theorem diffuse_update (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) (n : ℕ) :
    let r := internal D (op.iterate μ n)
    op.crossingProbability μ n = r^2 ∧ internal D (op.iterate μ (n+1)) = r*(1-r) := by
  have hp := diffuse_prob _ D op hd h (diffuse_iterate μ D op hd h hx n)
  refine ⟨hp, ?_⟩
  rw [op.iterate_succ, internal_step _ D op hd h, hp]
  ring

theorem diffuse_tail (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) (n : ℕ) :
    op.remaining μ n = internal D (op.iterate μ n) := by
  have ht := (D.summable_crossing op μ hd).tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at ht
  have hz : Tendsto (fun i => internal D (op.iterate μ i)) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall ?_)
    intro i
    rw [(diffuse_update μ D op hd h hx i).1, Real.sqrt_sq (internal_nonneg D _)]
  simpa only [sub_zero] using tail_from_limit μ D op hd h hz n

theorem diffuse_absorb (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) (hr : internal D μ = 1) : op.remaining μ 1 = 0 := by
  rw [diffuse_tail μ D op hd h hx]
  have hh := (diffuse_update μ D op hd h hx 0).2
  change internal D (op.iterate μ 1) = internal D μ * (1-internal D μ) at hh
  rw [hh, hr, sub_self, mul_zero]

theorem diffuse_limits (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : Diffuse μ D) (hr : 0 < internal D μ) (hr' : internal D μ < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*op.remaining μ n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2*op.crossingProbability μ n) atTop (𝓝 1) ∧
    ∀ n, op.remaining μ n^2/op.crossingProbability μ n = 1 := by
  let T := op.remaining μ
  have hp (n : ℕ) : op.crossingProbability μ n = T n^2 := by
    unfold T
    rw [diffuse_tail μ D op hd h hx n]
    exact (diffuse_update μ D op hd h hx n).1
  have hs (n : ℕ) : T (n+1) = T n*(1-T n) := by
    unfold T
    rw [diffuse_tail μ D op hd h hx (n+1), diffuse_tail μ D op hd h hx n]
    exact (diffuse_update μ D op hd h hx n).2
  have hb (n : ℕ) : 0 < T n ∧ T n < 1 := by
    induction n with
    | zero =>
      unfold T
      rw [diffuse_tail μ D op hd h hx 0]
      exact ⟨hr, hr'⟩
    | succ n ih =>
      rw [hs n]
      exact ⟨mul_pos ih.1 (sub_pos.mpr ih.2), by linarith only [ih.2, sq_nonneg (T n)]⟩
  have he (n : ℕ) : (T (n+1))⁻¹ - (T n)⁻¹ = (1-T n)⁻¹ := by
    have h₁ := (hb n).1.ne'
    have h₂ := (sub_pos.mpr (hb n).2).ne'
    rw [hs n]
    field_simp
    ring
  have hc : Tendsto (fun n => (T (n+1))⁻¹ - (T n)⁻¹) atTop (𝓝 1) := by
    simp_rw [he]
    simpa using ((D.remaining_tendsto op μ hd).const_sub 1).inv₀ (by norm_num)
  have hl := reciprocal_limit zero_lt_one hc
  rw [inv_one] at hl
  refine ⟨hl, ?_, ?_⟩
  · simp_rw [hp, ← mul_pow]
    simpa using hl.pow 2
  intro n
  rw [hp]
  exact div_self (pow_ne_zero 2 (hb n).1.ne')

end LinearRate.RankTwo

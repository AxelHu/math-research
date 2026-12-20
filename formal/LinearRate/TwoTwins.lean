import LinearRate.TwoBound

/-! Persistence of the extremizers. Two equal internal atoms remain
equal under every update. Their total mass is allowed to be arbitrary. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

include op in
theorem twins_prob (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {x y : X}
    (hc : (x,y) ∈ crossings X) (hx : 2 * point μ x = internal D μ)
    (hy : 2 * point μ y = internal D μ) :
    prob μ = 2 * point μ x ^ 2 := by
  have he : point μ y = point μ x := by linarith only [hx, hy]
  have hu := diagonal_bound D op μ hd h hc
  have hl := pair_lower D μ (D.measurable_crossings op hd) hd hc
  rw [he, ← hx] at hu
  rw [he] at hl
  linarith only [hu, hl]

theorem twins_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (ht : twins D μ) :
    twins D (op.uncross μ) ∧ prob (op.uncross μ) = prob μ * stepFactor (prob μ) := by
  obtain ⟨x, y, hc, hx, hy⟩ := ht
  have hp := twins_prob μ D op hd h hc hx hy
  have he : point μ y = point μ x := by linarith only [hx, hy]
  have hx' : 2 * point (op.uncross μ) x = internal D (op.uncross μ) := by
    rw [point_step μ D op hd h (data D h hc).1, internal_step μ D op hd h, hp, ← hx]
    ring
  have hy' : 2 * point (op.uncross μ) y = internal D (op.uncross μ) := by
    rw [point_step μ D op hd h (data D h hc).2.1, he,
      internal_step μ D op hd h, hp, ← hx]
    ring
  refine ⟨⟨x, y, hc, hx', hy'⟩, ?_⟩
  rw [twins_prob _ D op hd h hc hx' hy', point_step μ D op hd h (data D h hc).1,
    hp, ← hx, stepFactor, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_sq (point_nonneg μ x)]
  ring

theorem step_equality (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    prob (op.uncross μ) = prob μ * stepFactor (prob μ) ↔ prob μ = 0 ∨ twins D μ := by
  constructor
  · intro he
    rcases (prob_nonneg μ).eq_or_lt with hz | hp
    · exact Or.inl hz.symm
    exact Or.inr (step_necessary μ D op hd h he hp)
  rintro (hz | ht)
  · refine le_antisymm (sharp_step μ D op hd h) ?_
    rw [hz, zero_mul]
    exact prob_nonneg _
  exact (twins_step μ D op hd h ht).2

theorem root_step_identity {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Real.sqrt (2 * (p * stepFactor p)) + p = Real.sqrt (2*p) := by
  let t := Real.sqrt (p/2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t < 1 := root_small hu
  have ht2 : t ^ 2 = p/2 := Real.sq_sqrt (by positivity)
  have h2 : 2 * p = (2*t)^2 := by linarith only [ht2]
  have he : 2 * (p * stepFactor p) = (2*t*(1-t))^2 := by
    rw [← mul_assoc, h2, mul_pow (2*t) (1-t)]
    rfl
  rw [he, h2, Real.sqrt_sq (mul_nonneg (by positivity) (sub_nonneg.mpr ht'.le)),
    Real.sqrt_sq (by positivity)]
  linarith only [ht2]

theorem root_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    Real.sqrt (2 * prob (op.uncross μ)) + prob μ ≤ Real.sqrt (2 * prob μ) := by
  rw [← root_step_identity (prob_nonneg μ) (prob_le μ)]
  exact add_le_add_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (sharp_step μ D op hd h) (by norm_num))) _

theorem root_step_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    Real.sqrt (2 * prob (op.uncross μ)) + prob μ = Real.sqrt (2 * prob μ) ↔
      prob μ = 0 ∨ twins D μ := by
  rw [← root_step_identity (prob_nonneg μ) (prob_le μ), add_left_inj,
    ← step_equality μ D op hd h]
  constructor
  · intro he
    have hs := congrArg (fun t : ℝ => t^2) he
    dsimp only at hs
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (prob_nonneg _)),
      Real.sq_sqrt (show 0 ≤ 2 * (prob μ * stepFactor (prob μ)) by
        exact mul_nonneg (by norm_num) (mul_nonneg (prob_nonneg μ) (sq_nonneg _)))] at hs
    linarith only [hs]
  intro he
  rw [he]

end LinearRate.RankTwo

import RankTwoDynamics.TailEquality

/-! Equality in the mass-only one-step refinement. For positive crossing
probability the only extra extremizers beyond equal twins are diffuse. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

theorem defect_strict {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hu : p < r^2) :
    (2 - Real.sqrt 2)/r - 1/2 < defectFactor r p := by
  refine lt_of_le_of_lt (defectFactor_lower hr (sq_nonneg r) le_rfl) ?_
  have ht := Real.sqrt_lt_sqrt (show 0 ≤ p/2 by positivity)
    (show p/2 < r^2/2 by linarith only [hu])
  unfold defectFactor
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem diffuse_step_scalar {r : ℝ} (hr : 0 < r) :
    (r-r^2)^2 = r^2 * (stepFactor (r^2) - ((2-Real.sqrt 2)/r-1/2) * r^2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt (r^2/2) = Real.sqrt 2 * r / 2 := by
    have he : r^2/2 = (Real.sqrt 2*r/2)^2 := by rw [div_pow, mul_pow, hs]; ring
    rw [he, Real.sqrt_sq (by positivity)]
  unfold stepFactor
  rw [ht]
  field_simp
  ring_nf
  rw [hs]
  ring

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {x y : X}

include op in
theorem less_than_diffuse (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (ht : TopPair μ D x y) (hn : ¬ Diffuse μ D) :
    prob μ < internal D μ ^ 2 := by
  have hx : 0 < point μ x := by
    by_contra! hz
    exact hn fun z hh => le_antisymm ((ht.largest z hh).trans hz) (point_nonneg μ z)
  linarith only [diagonal_bound D op μ hd h (top_crossing μ D h ht),
    sq_pos_of_pos hx, sq_nonneg (point μ y)]

theorem twins_price_zero (h : D.dim ⊤ = 2) (ht : TopPair μ D x y) (hw : twins D μ) :
    pairPrice (internal D μ) (point μ x) (point μ y) = 0 := by
  obtain ⟨s,t,hc,hs,ht'⟩ := hw
  have hb := least_pair μ D ht (data D h hc).1 (data D h hc).2.1
    (fun hst => hc (Or.inl hst.le))
  have he : pairPrice (internal D μ) (point μ s) (point μ t) = 0 := by
    unfold pairPrice
    rw [min_eq_right (by linarith only [hs]), min_eq_right (by linarith only [ht'])]
    ring
  exact le_antisymm (hb.trans_eq he) (pairPrice_nonneg _ _ _)

theorem diffuse_price (ht : TopPair μ D x y) (hx : Diffuse μ D) :
    pairPrice (internal D μ) (point μ x) (point μ y) = internal D μ := by
  unfold pairPrice
  rw [hx _ ht.first, hx _ ht.second,
    min_eq_left (div_nonneg (internal_nonneg D μ) (by norm_num)), sub_zero, sub_zero]

theorem stable_step_mass_equal (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hp : 0 < prob μ) (ht : TopPair μ D x y) :
    let r := internal D μ
    let B := pairPrice r (point μ x) (point μ y)
    prob (op.uncross μ) = prob μ *
      (stepFactor (prob μ) - ((2 - Real.sqrt 2)/r - 1/2) * B^2) ↔
      twins D μ ∨ Diffuse μ D := by
  dsimp only
  have hr := positive_internal μ D h hp
  constructor
  · intro he
    by_cases hx : Diffuse μ D
    · exact Or.inr hx
    have hc := defect_strict hr hp.le (less_than_diffuse μ D op hd h ht hx)
    rcases (pairPrice_nonneg (internal D μ) (point μ x) (point μ y)).eq_or_lt with hz | hh
    · rw [← hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at he
      exact Or.inl (step_necessary μ D op hd h he hp)
    have hu := (stable_step μ D op hd h hp ht).trans_lt (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hc (sq_pos_of_pos hh)) _) hp)
    exact (hu.ne he).elim
  rintro (hw | hx)
  · rw [twins_price_zero μ D h ht hw, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact (twins_step μ D op hd h hw).2
  have hh : Diffuse (op.uncross μ) D := diffuse_iterate μ D op hd h hx 1
  rw [diffuse_price μ D ht hx, diffuse_prob _ D op hd h hh,
    internal_step _ D op hd h, diffuse_prob _ D op hd h hx]
  exact diffuse_step_scalar hr

end LinearRate.RankTwo

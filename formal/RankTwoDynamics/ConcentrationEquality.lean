import RankTwoDynamics.Concentration
import RankTwoDynamics.Diffuse

/-! A positive atom witnesses strict increase of normalized diagonal
mass unless the entire internal law is uniform on its leaders. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {S : Finset X} {a η z : ℝ}

/-- Uniform positive internal mass on a finite set, including one point. -/
def UniformInternal : Prop :=
  ∃ (S : Finset X) (a η : ℝ), Leaders μ D S a η ∧ internal D μ = (S.card : ℝ) * a

include op in
theorem leader_cross_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) :
    prob μ = internal D μ * (internal D μ - a) ↔
      internal D μ = (S.card : ℝ) * a := by
  have hy := sub_nonneg.mpr (leader_capacity μ D op hd hl)
  have hdg := leader_diagonal μ D op hd h hl
  have hu := hdg.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hy)
  constructor
  · intro he
    rcases hy.eq_or_lt with h0 | hpos
    · exact sub_eq_zero.mp h0.symm
    linarith only [hu, he, mul_pos (mul_pos hl.gap hl.pos) hpos]
  intro he
  have he' := congrArg (fun t : ℝ => t * a) he
  dsimp only at he'
  apply le_antisymm _ (leader_cross μ D op hd h hl)
  linarith only [hdg.1, he']

theorem leader_full_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hf : internal D μ = (S.card : ℝ) * a) :
    internal D (op.uncross μ) = (1-internal D μ+a)*internal D μ ∧
    internal D (op.uncross μ) = (S.card : ℝ) * (a*(1-internal D μ+a)) := by
  rw [internal_step μ D op hd h, (leader_cross_eq μ D op hd h hl).mpr hf, hf]
  constructor <;> ring

theorem leader_concentration_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hz : 0 ≤ z)
    (he : internal D (op.uncross μ) = z * internal D μ) :
    prob (op.uncross μ) = z^2 * prob μ ↔ internal D μ = (S.card : ℝ) * a := by
  obtain ⟨x,hx⟩ := hl.populated
  have hi := hl.internal hx
  have ha := hl.mass x hx
  constructor
  · intro hp
    have hw := concentration_point μ D op hd h hz he hi
    rw [hp, sub_self, ha] at hw
    have hu : 0 < a * (a + 2*z) :=
      mul_pos hl.pos (add_pos_of_pos_of_nonneg hl.pos (by positivity))
    have h0 : (1-internal D μ+a-z)^2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rw [← mul_assoc] at hw
      exact nonpos_of_mul_nonpos_right hw hu
    have ht := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [internal_step μ D op hd h, ← ht] at he
    exact (leader_cross_eq μ D op hd h hl).mp (by linarith only [he])
  intro hf
  obtain ⟨hr, hr'⟩ := leader_full_step μ D op hd h hl hf
  have hrpos := hl.pos.trans_le (ha.ge.trans (point_le μ D hi))
  have hz' := mul_right_cancel₀ hrpos.ne' (he.symm.trans hr)
  rw [(leader_cross_eq _ D op hd h (leader_step μ D op hd h hl)).mpr hr',
    (leader_cross_eq μ D op hd h hl).mpr hf, hr, hz']
  ring

theorem concentration_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hz : 0 ≤ z) (he : internal D (op.uncross μ) = z * internal D μ) :
    prob (op.uncross μ) = z^2 * prob μ ↔ Diffuse μ D ∨ UniformInternal μ D := by
  constructor
  · intro hp
    by_cases ha : ∃ x ∈ interiorSet D, 0 < point μ x
    · obtain ⟨S,a,η,hl⟩ := leaders_exist μ D op hd ha
      exact Or.inr ⟨S,a,η,hl,(leader_concentration_eq μ D op hd h hl hz he).mp hp⟩
    exact Or.inl (fun x hx => le_antisymm
      (not_lt.mp fun hpos => ha ⟨x, hx, hpos⟩) (point_nonneg μ x))
  rintro (hdif | ⟨S,a,η,hl,hf⟩)
  · have hnext : Diffuse (op.uncross μ) D := by
      intro x hx
      rw [point_step μ D op hd h hx, hdif x hx, zero_mul]
    rw [diffuse_prob _ D op hd h hnext, diffuse_prob μ D op hd h hdif, he, mul_pow]
  exact (leader_concentration_eq μ D op hd h hl hz he).mpr hf

theorem multiple_ratio_equal_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) :
    internal D μ^2 / prob μ = internal D (op.uncross μ)^2 / prob (op.uncross μ) ↔
      internal D μ = (S.card : ℝ) * a := by
  obtain ⟨x,hx⟩ := hl.populated
  have hr := hl.pos.trans_le ((hl.mass x hx).ge.trans (point_le μ D (hl.internal hx)))
  have hp := multiple_positive μ D op hd h hl hm
  have hp' := multiple_positive _ D op hd h (leader_step μ D op hd h hl) hm
  let z := internal D (op.uncross μ) / internal D μ
  have he : internal D (op.uncross μ) = z * internal D μ :=
    (div_mul_cancel₀ _ hr.ne').symm
  have hz : 0 ≤ z := div_nonneg (internal_nonneg D _) hr.le
  rw [← leader_concentration_eq μ D op hd h hl hz he, div_eq_div_iff hp.ne' hp'.ne',
    he, mul_pow]
  rw [show z^2 * internal D μ^2 * prob μ =
    internal D μ^2 * (z^2 * prob μ) by ring]
  exact mul_right_inj' (pow_ne_zero 2 hr.ne')

include D in
theorem multiple_ratio_equal (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) (n : ℕ) :
    op.remaining μ n^2 / op.crossingProbability μ n =
      op.remaining μ (n+1)^2 / op.crossingProbability μ (n+1) ↔
        internal D (op.iterate μ n) = (S.card : ℝ) * leading μ D op a n := by
  rw [multiple_tail μ D op hd h hl hm n, multiple_tail μ D op hd h hl hm (n+1)]
  change internal D (op.iterate μ n)^2 / prob (op.iterate μ n) =
    internal D (op.iterate μ (n+1))^2 / prob (op.iterate μ (n+1)) ↔ _
  rw [op.iterate_succ]
  exact multiple_ratio_equal_step _ D op hd h (leaders_iterate μ D op hd h hl n) hm

end LinearRate.RankTwo

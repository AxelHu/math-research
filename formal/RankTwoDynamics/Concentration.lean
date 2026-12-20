import RankTwoDynamics.AtomMoment

/-! A nonnegative integral gives the change in normalized diagonal
mass. A single positive atom contributes a witness to strictness. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X) {z : ℝ}

include op in
theorem concentration_nonneg (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hz : 0 ≤ z) (x : X) : 0 ≤ concentrationGain μ D z x := by
  exact mul_nonneg (mul_nonneg (bit_nonneg _ _)
    (add_nonneg (internalAtom_range μ D op hd h x).1 (by positivity))) (sq_nonneg _)

theorem concentration_formula (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (he : internal D (op.uncross μ) = z * internal D μ) :
    z^2 * prob μ - prob (op.uncross μ) =
      ∫ x, concentrationGain μ D z x ∂(μ : Measure X) := by
  rw [(concentration_moment μ D op hd h z).2, he]
  ring

theorem concentration_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hz : 0 ≤ z) (he : internal D (op.uncross μ) = z * internal D μ) :
    prob (op.uncross μ) ≤ z^2 * prob μ := by
  apply sub_nonneg.mp
  rw [concentration_formula μ D op hd h he]
  exact integral_nonneg (concentration_nonneg μ D op hd h hz)

theorem concentration_point (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hz : 0 ≤ z) (he : internal D (op.uncross μ) = z * internal D μ)
    {x : X} (hx : x ∈ interiorSet D) :
    point μ x * ((point μ x + 2*z) * (1-internal D μ+point μ x-z)^2) ≤
      z^2 * prob μ - prob (op.uncross μ) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hs := measurableSet_singleton x
  have hi : Integrable (bit {x}) (μ : Measure X) := (integrable_const _).indicator hs
  let F := concentrationGain μ D z
  have hl (y : X) : bit {x} y * F x ≤ F y := by
    by_cases hy : y = x
    · rw [hy, bit, Set.indicator_of_mem (Set.mem_singleton x), one_mul]
    rw [bit, Set.indicator_of_notMem (show y ∉ ({x} : Set X) from hy), zero_mul]
    exact concentration_nonneg μ D op hd h hz y
  have hh := integral_mono (hi.mul_const (F x)) (concentration_moment μ D op hd h z).1 hl
  rw [integral_mul_const, bit_mass hs, ← concentration_formula μ D op hd h he] at hh
  have hf : F x = (point μ x + 2*z) * (1-internal D μ+point μ x-z)^2 := by
    unfold F concentrationGain
    rw [bit, Set.indicator_of_mem hx, one_mul, internalAtom_eq μ D op hd h hx,
      keep, degree_eq D op μ hd h hx]
    ring
  rw [hf] at hh
  exact hh

theorem ratio_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hp : 0 < prob μ) (hp' : 0 < prob (op.uncross μ)) :
    internal D μ^2 / prob μ ≤ internal D (op.uncross μ)^2 / prob (op.uncross μ) := by
  have hr : 0 < internal D μ := by
    rcases (internal_nonneg D μ).eq_or_lt with hz | hr
    · have hu := prob_internal D μ h
      rw [← hz, zero_pow (by decide : 2 ≠ 0)] at hu
      exact (hp.not_ge hu).elim
    exact hr
  let z := internal D (op.uncross μ) / internal D μ
  have he : internal D (op.uncross μ) = z * internal D μ :=
    (div_mul_cancel₀ _ hr.ne').symm
  have hh := concentration_step μ D op hd h (div_nonneg (internal_nonneg D _) hr.le) he
  rw [div_le_div_iff₀ hp hp', he, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (internal D μ))]

variable {S : Finset X} {a η : ℝ}

include op in
theorem multiple_positive (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) : 0 < prob μ := by
  have hm' : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card from hm)
  have hr := (mul_pos (lt_trans zero_lt_one hm') hl.pos).trans_le
    (leader_capacity μ D op hd hl)
  exact (mul_pos (tieCoeff_pos hm') (sq_pos_of_pos hr)).trans_le
    (leader_sharp μ D op hd h hl hm').1

include D in
theorem multiple_ratio_monotone (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) :
    Monotone (fun n => op.remaining μ n^2 / op.crossingProbability μ n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp (i : ℕ) := multiple_positive _ D op hd h (leaders_iterate μ D op hd h hl i) hm
  have hs := hp (n+1)
  rw [op.iterate_succ] at hs
  rw [multiple_tail μ D op hd h hl hm n, multiple_tail μ D op hd h hl hm (n+1)]
  change internal D (op.iterate μ n)^2 / prob (op.iterate μ n) ≤
    internal D (op.iterate μ (n+1))^2 / prob (op.iterate μ (n+1))
  rw [op.iterate_succ]
  exact ratio_step _ D op hd h (hp n) hs

end LinearRate.RankTwo

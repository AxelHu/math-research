import RankTwoDynamics.TieOrbit
import RankTwoDynamics.TailCap
import Mathlib.Analysis.SpecificLimits.Normed

/-! A unique largest internal point remains positive in the limit.
Its survival gives a geometric contraction and vanishing normalized
time constants. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {S : Finset X} {a η : ℝ}

theorem winner_geometric (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : S.card = 1) :
    ∃ A : ℝ, 0 < A ∧ A ≤ 1 ∧
      a * Real.exp (-(internal D μ - a) / a / η) ≤ A ∧
      Tendsto (leading μ D op a) atTop (𝓝 A) ∧
      Tendsto (fun n => internal D (op.iterate μ n)) atTop (𝓝 A) ∧
      (∀ n, op.remaining μ n = internal D (op.iterate μ n) - A) ∧
      (∀ n, A * op.remaining μ n ≤ op.crossingProbability μ n) ∧
      (∀ n k, op.remaining μ (k+n) ≤ (1-A)^k * op.remaining μ n) := by
  have he := leader_evolution μ D op hd h hl
  have hc : (S.card : ℝ) = 1 := by exact_mod_cast hm
  obtain ⟨A, hA, hb, ha, hr⟩ := he.winner hc
  have hu : A ≤ 1 := le_of_tendsto' hr (fun n => internal_le D (op.iterate μ n))
  have ht := tail_from_limit μ D op hd h hr
  have hp (n : ℕ) : A * op.remaining μ n ≤ op.crossingProbability μ n := by
    obtain ⟨x, hx⟩ := hl.populated
    have hh := leaders_iterate μ D op hd h hl n
    have ha' : A ≤ leading μ D op a n :=
      le_of_tendsto ha ((eventually_ge_atTop n).mono fun _ hk => he.decreasing hk)
    have hl' := tail_point μ D op hd h n (hh.internal hx)
    have hs := point_crossing (op.iterate μ n) D op hd h (hh.internal hx)
    rw [hh.mass x hx] at hs hl'
    have hm' := mul_le_mul_of_nonneg_left hl' hh.pos.le
    have hn' := mul_le_mul_of_nonneg_right ha' (op.remaining_nonneg μ n)
    change A * op.remaining μ n ≤ prob (op.iterate μ n)
    linarith only [hs, hm', hn']
  refine ⟨A, hA, hu, ?_, ha, hr, ht, hp, ?_⟩
  · change a * Real.exp (-((internal D μ - (S.card:ℝ)*a)/a) / η) ≤ A at hb
    rwa [hc, one_mul, ← neg_div] at hb
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+n = k+n+1 by omega, pow_succ']
    have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu)
    have hs := op.remaining_step μ (D.summable_crossing op μ hd) (k+n)
    linarith only [hh, hs, hp (k+n)]

theorem winner_limits (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) (hm : S.card = 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*op.remaining μ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2*op.crossingProbability μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => op.remaining μ n^2/op.crossingProbability μ n) atTop (𝓝 0) := by
  obtain ⟨A, hA, hu, _, _, _, _, hp, hg⟩ := winner_geometric μ D op hd h hl hm
  have hh (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^k*op.remaining μ n) atTop (𝓝 0) := by
    have hb := (tendsto_pow_const_mul_const_pow_of_lt_one k
      (sub_nonneg.mpr hu) (by linarith only [hA])).mul_const (op.remaining μ 0)
    rw [zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => mul_nonneg (by positivity) (op.remaining_nonneg μ n)) (fun n => ?_)
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg 0 n) (by positivity)
  refine ⟨by simpa only [pow_one] using hh 1, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh 2)
      (fun n => mul_nonneg (sq_nonneg _) (op.crossing_nonneg μ n)) (fun n => ?_)
    have hs := op.remaining_step μ (D.summable_crossing op μ hd) n
    exact mul_le_mul_of_nonneg_left (by linarith only [hs, op.remaining_nonneg μ (n+1)])
      (sq_nonneg _)
  have ht := (D.remaining_tendsto op μ hd).div_const A
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (sq_nonneg _) (op.crossing_nonneg μ n)) (fun n => ?_)
  dsimp only
  rcases (op.crossing_nonneg μ n).eq_or_lt with hz | hpos
  · rw [← hz, div_zero]
    exact div_nonneg (op.remaining_nonneg μ n) hA.le
  rw [div_le_div_iff₀ hpos hA]
  linarith only [mul_le_mul_of_nonneg_left (hp n) (op.remaining_nonneg μ n)]

end LinearRate.RankTwo

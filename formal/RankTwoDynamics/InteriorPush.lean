import RankTwoDynamics.InteriorDual

/-! Pulling back a centered test through either coordinate of a mixed
pair preserves a contrast bound, even when its center is nonzero. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology
open AnalyticSpectrum.Uncross.Dimension (pairTest)

variable {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)

private theorem average_interval {f g : X → ℝ} {c b : ℝ}
    (hf : Integrable f (μ : Measure X)) (hg : Integrable g (μ : Measure X))
    (hb : ∀ x, |f x - g x - c| ≤ b) :
    |(∫ x, f x ∂(μ : Measure X)) - (∫ x, g x ∂(μ : Measure X)) - c| ≤ b := by
  have hl : (fun _ : X => c-b) ≤ fun x => f x-g x := fun x =>
    by linarith only [(abs_le.mp (hb x)).1]
  have hu : (fun x => f x-g x) ≤ fun _ : X => c+b := fun x =>
    by linarith only [(abs_le.mp (hb x)).2]
  have h₁ := integral_mono (integrable_const _) (hf.sub hg) hl
  have h₂ := integral_mono (hf.sub hg) (integrable_const _) hu
  simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply, integral_sub hf hg] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

variable [Lattice X] [OrderTop X] (D : Dimension X) (op : Operations X)
  {c b : ℝ}

include op in
theorem interior_pair_bound (h : D.dim ⊤ = 2) (hb : InteriorBound D μ ν c b)
    {f : X → ℝ} (hf : InteriorTest D f) (y : X) :
    |(∫ x, pairTest f (x,y) ∂(μ : Measure X)) -
      (∫ x, pairTest f (x,y) ∂(ν : Measure X)) - c| ≤ b := by
  have hh := hb _ (hf.center op h y)
  have hi := ((hf.rank h).pair_right op y).test
  rw [integral_sub (hi _) (integrable_const _), integral_sub (hi _) (integrable_const _),
    integral_const, integral_const, probReal_univ, probReal_univ, one_smul,
    sub_sub_sub_cancel_right] at hh
  exact hh

theorem interior_bound_step (h : D.dim ⊤ = 2) (hb : InteriorBound D μ ν c b) :
    InteriorBound D (op.uncross μ) (op.uncross ν) c b := by
  intro f hf
  have hr := hf.rank h
  let I := fun ξ ζ : ProbabilityMeasure X =>
    ∫ z, pairTest f z ∂(ξ : Measure X).prod (ζ : Measure X)
  have hx : |I μ μ - I ν μ - c| ≤ b := by
    unfold I
    rw [integral_prod_symm _ (hr.pair_integrable op μ μ),
      integral_prod_symm _ (hr.pair_integrable op ν μ)]
    exact average_interval μ (hr.pair_integrable op μ μ).integral_prod_right
      (hr.pair_integrable op ν μ).integral_prod_right
      (interior_pair_bound μ ν D op h hb hf)
  have hy : |I ν μ - I ν ν - c| ≤ b := by
    unfold I
    rw [integral_prod _ (hr.pair_integrable op ν μ),
      integral_prod _ (hr.pair_integrable op ν ν)]
    refine average_interval ν (hr.pair_integrable op ν μ).integral_prod_left
      (hr.pair_integrable op ν ν).integral_prod_left ?_
    intro y
    have he : (fun x => pairTest f (y,x)) = (fun x => pairTest f (x,y)) := by
      funext x
      simp only [pairTest, inf_comm y x, sup_comm y x]
    rw [he]
    exact interior_pair_bound μ ν D op h hb hf y
  have hμ : I μ μ = 2 * ∫ x, f x ∂(op.uncross μ : Measure X) := hr.pair_formula μ op
  have hν : I ν ν = 2 * ∫ x, f x ∂(op.uncross ν : Measure X) := hr.pair_formula ν op
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2, hμ, hν]

theorem interior_bound_iterate (h : D.dim ⊤ = 2) (hb : InteriorBound D μ ν c b) (n : ℕ) :
    InteriorBound D (op.iterate μ n) (op.iterate ν n) c b := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [op.iterate_succ, op.iterate_succ]
    exact interior_bound_step _ _ D op h ih

theorem interior_bound_limit (h : D.dim ⊤ = 2) (hb : InteriorBound D μ ν c b)
    {α β : ProbabilityMeasure X} {s t : Finset X}
    (hα : ChainLimit op μ α s) (hβ : ChainLimit op ν β t) :
    InteriorBound D α β c b := by
  intro f hf
  have ht : Tendsto (fun n => b + 2 * (op.remaining μ n + op.remaining ν n))
      atTop (𝓝 b) := by
    simpa using ((hα.rate.add hβ.rate).const_mul 2).const_add b
  apply ge_of_tendsto' ht
  intro n
  have ha (x : X) := (abs_le.mp (hf.bound x)).1
  have hu (x : X) := (abs_le.mp (hf.bound x)).2
  have he := hα.integral n f (-1) 1 hf.measurable ha hu
  have hg := hβ.integral n f (-1) 1 hf.measurable ha hu
  have hh := interior_bound_iterate μ ν D op h hb n f hf
  rw [abs_le] at he hg hh ⊢
  constructor <;> linarith only [he.1, he.2, hg.1, hg.2, hh.1, hh.2]

end LinearRate.RankTwo

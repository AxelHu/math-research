import ChainDynamics.Stability.Tests

/-! The dual distance obtained from measurable rank-Lipschitz tests
contracts under the uncrossing operator. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open MeasureTheory Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X] (D : Dimension X)
    (μ ν : ProbabilityMeasure X)

def RankBound (b : ℝ) : Prop := ∀ f : X → ℝ, D.RankTest f →
  |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(ν : Measure X))| ≤ b

def rankDistance : ℝ := sSup ((fun f : X → ℝ =>
  |(∫ x, f x ∂(μ : Measure X)) - (∫ x, f x ∂(ν : Measure X))|) '' {f | D.RankTest f})

theorem rankDistance_le {b : ℝ} (hb : D.RankBound μ ν b) : D.rankDistance μ ν ≤ b := by
  unfold rankDistance
  refine csSup_le ?_ ?_
  · exact ⟨_, bit ∅, D.bit_rankTest MeasurableSet.empty, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

variable [OrderTop X]

theorem rankBound_tv : D.RankBound μ ν ((D.dim ⊤ : ℝ) * tv μ ν) := by
  intro f hf
  obtain ⟨a, ha, hb⟩ := hf.bounds
  have h : a ≤ a + D.rankR ⊤ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hi := tv_integral μ ν hf.measurable ha hb h
  rw [add_sub_cancel_left, mul_comm] at hi
  exact hi

theorem bound_rankDistance : D.RankBound μ ν (D.rankDistance μ ν) := by
  intro f hf
  unfold rankDistance
  refine le_csSup ?_ ⟨f, hf, rfl⟩
  refine ⟨(D.dim ⊤ : ℝ) * tv μ ν, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact D.rankBound_tv μ ν g hg

theorem rankDistance_le_tv : D.rankDistance μ ν ≤ (D.dim ⊤ : ℝ) * tv μ ν :=
  D.rankDistance_le μ ν (D.rankBound_tv μ ν)

theorem tv_le_rankDistance : tv μ ν ≤ D.rankDistance μ ν := by
  apply tv_le
  intro U hU
  have h := D.bound_rankDistance μ ν _ (D.bit_rankTest hU)
  rw [bit_mass hU, bit_mass hU] at h
  exact h

omit [OrderTop X] [Lattice X] in
private theorem average_difference {h g : X → ℝ} {b : ℝ}
    (hh : Integrable h (μ : Measure X)) (hg : Integrable g (μ : Measure X))
    (hbg : ∀ x, |h x - g x| ≤ b) :
    |(∫ x, h x ∂(μ : Measure X)) - (∫ x, g x ∂(μ : Measure X))| ≤ b := by
  rw [← integral_sub hh hg]
  apply abs_integral_le_integral_abs.trans
  have hmono := integral_mono (hh.sub hg).abs (integrable_const b)
    (show (fun x => |h x - g x|) ≤ (fun _ => b) from hbg)
  simpa using hmono

variable (op : Operations X)

theorem RankTest.pair_formula {D : Dimension X} {f : X → ℝ} (hf : D.RankTest f) :
    (∫ z, pairTest f z ∂(μ : Measure X).prod (μ : Measure X)) =
      2 * (∫ x, f x ∂(op.uncross μ : Measure X)) := by
  have hfst := (hf.test (μ : Measure X)).comp_fst (μ : Measure X)
  have hsnd := (hf.test (μ : Measure X)).comp_snd (μ : Measure X)
  have hright : Integrable (fun z : X × X => f z.1 + f z.2)
      ((μ : Measure X).prod (μ : Measure X)) := hfst.add hsnd
  have h := (op.change_formula μ hf.test).2
  change (∫ z, pairTest f z - (f z.1 + f z.2) ∂(μ : Measure X).prod (μ : Measure X)) = _ at h
  rw [integral_sub (hf.pair_integrable op μ μ) hright, integral_add hfst hsnd,
    integral_fun_fst, integral_fun_snd] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith

theorem rankBound_step {b : ℝ} (hb : D.RankBound μ ν b) :
    D.RankBound (op.uncross μ) (op.uncross ν) b := by
  intro f hf
  let I := fun (ξ ζ : ProbabilityMeasure X) =>
    ∫ z, pairTest f z ∂(ξ : Measure X).prod (ζ : Measure X)
  have hx : |I μ μ - I ν μ| ≤ b := by
    unfold I
    rw [integral_prod_symm _ (hf.pair_integrable op μ μ),
      integral_prod_symm _ (hf.pair_integrable op ν μ)]
    exact average_difference μ (hf.pair_integrable op μ μ).integral_prod_right
      (hf.pair_integrable op ν μ).integral_prod_right (fun z => hb _ (hf.pair_right op z))
  have hy : |I ν μ - I ν ν| ≤ b := by
    unfold I
    rw [integral_prod _ (hf.pair_integrable op ν μ),
      integral_prod _ (hf.pair_integrable op ν ν)]
    exact average_difference ν (hf.pair_integrable op ν μ).integral_prod_left
      (hf.pair_integrable op ν ν).integral_prod_left (fun z => hb _ (hf.pair_left op z))
  have h := (abs_sub_le (I μ μ) (I ν μ) (I ν ν)).trans (add_le_add hx hy)
  unfold I at h
  rw [hf.pair_formula μ op, hf.pair_formula ν op, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

theorem rankDistance_step :
    D.rankDistance (op.uncross μ) (op.uncross ν) ≤ D.rankDistance μ ν :=
  D.rankDistance_le _ _ (D.rankBound_step μ ν op (D.bound_rankDistance μ ν))

theorem rankDistance_iterate (n : ℕ) :
    D.rankDistance (op.iterate μ n) (op.iterate ν n) ≤ D.rankDistance μ ν := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [op.iterate_succ, op.iterate_succ]
    exact (D.rankDistance_step _ _ op).trans ih

theorem tv_iterate (n : ℕ) :
    tv (op.iterate μ n) (op.iterate ν n) ≤ (D.dim ⊤ : ℝ) * tv μ ν :=
  (D.tv_le_rankDistance _ _).trans
    ((D.rankDistance_iterate μ ν op n).trans (D.rankDistance_le_tv μ ν))

end AnalyticSpectrum.Uncross.Dimension

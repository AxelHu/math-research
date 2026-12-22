import CutOverlaps.PairPeriodPoints

/-! Exact order of decay for a nonconstant analytic observation
on a sequence with known leading term. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Line.Period

def Leading (u : ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ Tendsto (fun n => u n / t ^ n) atTop (𝓝 a)

theorem analytic_abs {f : ℝ → ℝ} {c : ℝ} (hf : AnalyticAt ℝ f c) (nz : f c ≠ 0) :
    AnalyticAt ℝ (fun y => |f y|) c := by
  rcases nz.lt_or_gt with neg|pos
  · apply hf.neg.congr
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds neg)] with y hy
    exact (abs_of_neg hy).symm
  apply hf.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds pos)] with y hy
  exact (abs_of_pos hy).symm

theorem order {f : ℝ → ℝ} {x : ℕ → ℝ} {c u : ℝ}
    (hf : AnalyticAt ℝ f c) (near : Tendsto x atTop (𝓝 c))
    (scale : Leading (fun n => x n - c) u)
    (change : ¬ ∀ᶠ n in atTop, f (x n) = f c) :
    ∃ k : ℕ, 0 < k ∧ Leading (fun n => f (x n)-f c) (u^k) := by
  have h : AnalyticAt ℝ (fun y => f y - f c) c := hf.sub analyticAt_const
  have nz : ¬ ∀ᶠ y in 𝓝 c, f y - f c = 0 := by
    intro eq
    exact change ((near.eventually eq).mono fun _ hy => sub_eq_zero.mp hy)
  obtain ⟨k,A,an,nonzero,eq⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nz
  have p : 0 < k := by
    by_contra! bad
    have zero := eq.self_of_nhds
    simp only [Nat.eq_zero_of_le_zero bad,pow_zero,one_smul,sub_self] at zero
    exact nonzero zero.symm
  obtain ⟨b,hb,t⟩ := scale
  have top := (t.pow k).mul (an.continuousAt.tendsto.comp near)
  refine ⟨k,p,b^k*A c,mul_ne_zero (pow_ne_zero _ hb) nonzero,top.congr' ?_⟩
  filter_upwards [near.eventually eq] with n hit
  change ((x n-c)/u^n)^k * A (x n) = (f (x n)-f c) / (u^k)^n
  rw [hit,smul_eq_mul,div_pow,←pow_mul,←pow_mul,Nat.mul_comm n k,div_mul_eq_mul_div]

end CutOverlaps.Line.Period

import CutOverlaps.LinePeriodTest

/-! The derivative identity at accumulating periodic points is analytic.
Use one of the two signs on an infinite subsequence. -/

noncomputable section
open Set Filter Topology Function Metric

namespace CutOverlaps.Line.Linearizer

variable {g P : ℝ → ℝ} {c : ℝ} (q : Linearizer g c)

theorem affine_tail (hc : c ∈ segment) (forward : MapsTo g segment segment)
    (smooth : AnalyticOnNhd ℝ g segment) (size : 0 < |deriv g c| ∧ |deriv g c| < 1)
    (inv : MapsTo P segment segment) (an : AnalyticOnNhd ℝ P segment) (moved : P c ≠ c)
    (test : Repeated g P c) :
    ∃ m : ℝ, ∀ x ∈ segment, deriv q.h (P x) * deriv P x = m * deriv q.h x := by
  obtain ⟨d,seen⟩ := test
  have pd : 0 ≤ d := by
    obtain ⟨n,x,_,_,eq⟩ := seen.exists
    exact nonneg_of_mul_nonneg_right (eq ▸ abs_nonneg _) (pow_pos size.1 n)
  have nz := abs_pos.mp size.1
  have many : ∃ᶠ x in 𝓝[≠] c, |deriv (q.h ∘ P) x| = |d * deriv q.h x| := by
    intro avoid
    obtain ⟨ε,pos,small⟩ := Metric.mem_nhdsWithin_iff.mp avoid
    obtain ⟨n,⟨x,hx,fix,eq⟩,close⟩ :=
      (seen.and_eventually (q.near_center forward hc size.2 nz inv moved ε pos)).exists
    obtain ⟨ne,dist⟩ := close x hx fix
    apply small (show x ∈ ball c ε ∩ {c}ᶜ from ⟨mem_ball.mpr dist,ne⟩)
    rw [q.periodic_value forward smooth inv an nz hx fix eq,abs_mul,abs_of_nonneg pd,mul_comm]
  have signs := frequently_or_distrib.mp (many.mono (fun _ h => abs_eq_abs.mp h))
  obtain ⟨m,eq⟩ : ∃ m : ℝ, ∃ᶠ x in 𝓝[≠] c, deriv (q.h ∘ P) x = m * deriv q.h x := by
    rcases signs with plus|minus
    · exact ⟨d,plus⟩
    exact ⟨-d,minus.mono fun _ h => by rw [neg_mul]; exact h⟩
  have lhs := (q.analytic.comp an inv).deriv
  have rhs : AnalyticOnNhd ℝ (fun x => m * deriv q.h x) segment :=
    analyticOnNhd_const.mul q.analytic.deriv
  have identity := lhs.eqOn_of_preconnected_of_frequently_eq rhs
    (convex_Icc _ _).isPreconnected hc eq
  refine ⟨m,fun x hx => ?_⟩
  have result := identity hx
  rwa [deriv_comp x (q.analytic _ (inv hx)).differentiableAt
    (an _ hx).differentiableAt] at result

theorem differences (inv : MapsTo P segment segment) (an : AnalyticOnNhd ℝ P segment)
    {m : ℝ} (identity : ∀ x ∈ segment, deriv q.h (P x) * deriv P x = m * deriv q.h x) :
    ∀ x ∈ segment, q.h (P x) - q.h (P 0) = m * (q.h x - q.h 0) := by
  let T (x : ℝ) := q.h (P x) - m * q.h x
  have zero (x : ℝ) (hx : x ∈ segment) : HasDerivAt T 0 x := by
    have inner := (an _ hx).differentiableAt.hasDerivAt
    have outer := (q.analytic _ (inv hx)).differentiableAt.hasDerivAt
    have res := (outer.comp x inner).sub
      ((q.analytic _ hx).differentiableAt.hasDerivAt.const_mul m)
    rw [identity x hx,sub_self] at res
    exact res
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl|lt
  · simp
  have sub : Icc 0 x ⊆ segment := Icc_subset_Icc_right hx.2
  obtain ⟨y,hy,eq⟩ := exists_deriv_eq_slope T lt
    (fun t ht => (zero t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (zero t (sub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
  rw [(zero _ (sub (Ioo_subset_Icc_self hy))).deriv,eq_div_iff (sub_ne_zero.mpr lt.ne'),
    zero_mul] at eq
  dsimp [T] at eq
  rw [mul_sub]
  linarith only [eq]

end CutOverlaps.Line.Linearizer

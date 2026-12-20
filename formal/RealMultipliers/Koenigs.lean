import RealMultipliers.Series

/-! A global holomorphic linearizing chart on a bounded domain. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers

namespace Attracting
variable {Ω : Set ℂ} {f : ℂ → ℂ} {p : ℂ} (A : Attracting Ω f p)
include A

theorem local_chart :
    AnalyticAt ℂ (koenigs f p) p ∧ deriv (koenigs f p) p = 1 := by
  obtain ⟨r, u, hr, hsub, hu, he⟩ := A.estimate_series
  have hdiff := fun n => (A.increment_hol n).mono hsub
  have hsum := Complex.differentiableOn_tsum_of_summable_norm hu hdiff isOpen_ball he
  have hder := Complex.hasSum_deriv_of_summable_norm hu hdiff isOpen_ball he (mem_ball_self hr)
  have hzero : deriv (fun z => ∑' n, increment f p n z) p = 0 := by
    apply hder.unique
    simpa only [A.increment_flat] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  constructor
  · have h : DifferentiableOn ℂ (koenigs f p) (ball p r) :=
      (differentiableOn_id.sub_const p).add hsum
    exact h.analyticOnNhd isOpen_ball p (mem_ball_self hr)
  · have hs := (hsum.differentiableAt (ball_mem_nhds p hr)).hasDerivAt
    rw [hzero] at hs
    exact (((hasDerivAt_id' p).sub_const p).add hs).deriv.trans (add_zero _)

theorem analytic : AnalyticOnNhd ℂ (koenigs f p) Ω := by
  intro z hz
  obtain ⟨m, hm⟩ := ((A.converges hz).eventually A.local_chart.1.eventually_analyticAt).exists
  have hcmp : AnalyticAt ℂ (fun t => koenigs f p (f^[m] t) / deriv f p ^ m) z :=
    (hm.comp (A.iterate_hol m _ hz)).div_const
  apply hcmp.congr
  filter_upwards [A.op.eventually_mem hz] with t ht
  rw [A.iterate_intertwines ht, mul_div_cancel_left₀ _ (pow_ne_zero _ A.ne)]

theorem injective : InjOn (koenigs f p) Ω := by
  intro x hx y hy he
  have hne : deriv (koenigs f p) p ≠ 0 := by rw [A.local_chart.2]; exact one_ne_zero
  have hleft := A.local_chart.1.hasStrictDerivAt.eventually_left_inverse hne
  obtain ⟨m, hm, hm'⟩ := (((A.converges hx).eventually hleft).and
    ((A.converges hy).eventually hleft)).exists
  apply A.inj.iterate A.self m hx hy
  exact hm.symm.trans ((congrArg _ (show koenigs f p (f^[m] x) =
    koenigs f p (f^[m] y) by rw [A.iterate_intertwines hx, A.iterate_intertwines hy, he])).trans hm')

theorem regular {z : ℂ} (hz : z ∈ Ω) : deriv (koenigs f p) z ≠ 0 := by
  intro he
  have hprop : ∀ n : ℕ, deriv (koenigs f p) (f^[n] z) = 0 := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih =>
      let x := f^[n] z
      have hx : x ∈ Ω := A.self.iterate _ hz
      have hd := (A.analytic _ (A.self hx)).differentiableAt.hasDerivAt.comp x
        (A.hol _ hx).differentiableAt.hasDerivAt
      have hright := ((A.analytic _ hx).differentiableAt.hasDerivAt.const_mul
        (deriv f p)).congr_of_eventuallyEq
          (show koenigs f p ∘ f =ᶠ[𝓝 x] fun t => deriv f p * koenigs f p t from
            (A.op.eventually_mem hx).mono fun _ ht => A.intertwines ht)
      have eq := hd.unique hright
      change deriv (koenigs f p) x = 0 at ih
      rw [ih, mul_zero] at eq
      rw [iterate_succ_apply']
      exact (mul_eq_zero.mp eq).resolve_right (A.reg x hx)
  have hd := A.local_chart.1.deriv.continuousAt.tendsto.comp (A.converges hz)
  have hn := tendsto_nhds_unique hd
    (tendsto_const_nhds.congr (fun n => (hprop n).symm))
  exact one_ne_zero (A.local_chart.2.symm.trans hn)

/-- The domain image can be unbounded. The inverse is analytic by the local inverse theorem. -/
theorem chart : Chart Ω (koenigs f p '' Ω) (koenigs f p) (invFunOn (koenigs f p) Ω) := by
  let h := koenigs f p
  have hopen : IsOpen (h '' Ω) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    rw [← (A.analytic _ hz).hasStrictDerivAt.map_nhds_eq (A.regular hz)]
    exact image_mem_map (A.op.mem_nhds hz)
  have hleft : LeftInvOn (invFunOn h Ω) h Ω := A.injective.leftInvOn_invFunOn
  refine ⟨A.op, hopen, mapsTo_image _ _, ?_, hleft, ?_, A.analytic, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [hleft hz]
  · rintro _ ⟨z, hz, rfl⟩
    rw [hleft hz]
  · apply DifferentiableOn.analyticOnNhd _ hopen
    rintro _ ⟨z, hz, rfl⟩
    have hg := (A.analytic _ hz).hasStrictDerivAt.to_local_left_inverse (A.regular hz)
      ((A.op.eventually_mem hz).mono fun x hx => hleft hx)
    exact hg.hasDerivAt.differentiableAt.differentiableWithinAt

end Attracting

theorem dichotomy_of_real_fixed {Ω : Set ℂ} {T : Set (ℂ → ℂ)}
    (A : System Ω T) (K : CompactImages Ω T) (hb : Bornology.IsBounded Ω)
    (hm : ∀ p ∈ Ω, ∃ b ∈ T, b p ≠ p) {f : ℂ → ℂ} (hf : f ∈ T)
    (hs : ∀ z ∈ Ω, ‖deriv f z‖ < 1) :
    ConjugateHomothetic Ω T ∨ InvariantCurve Ω T := by
  obtain ⟨p, hp, hfix, hi⟩ := A.fixed hf
  have F : Attracting Ω f p := ⟨A.op, A.conn, hb, A.maps hf, A.hol hf, A.inj hf,
    fun _ => A.reg hf, hp, hfix, hs p hp⟩
  have he := ofReal_re_of_im hi
  refine F.chart.from_linearization (a := (deriv f p).re) A K hp F.value (hm p hp)
    (fun hzero => F.ne (he.symm.trans (by simp [hzero]))) ?_ ⟨f, hf, fun z hz => ?_⟩
  · rw [← Complex.norm_real, he]
    exact F.small
  · rw [he, F.intertwines hz]

end RealMultipliers

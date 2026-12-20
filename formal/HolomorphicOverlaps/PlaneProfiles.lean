import HolomorphicOverlaps.PlanePair

/-!
# The two profiles supplied by the short inner word

P and Q denote the two composed positive words, d the central derivative
of P and δ their central displacement. The proof allows any nonzero
normalizations meeting the two limits. It recovers the derivative
estimate for Q by differentiating the displacement profile locally.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Metric Topology

structure Profiles (O : Set ℂ) (P Q : MapSeq) (d δ : ℕ → ℂ) : Prop where
  domain : IsOpen O
  analytic : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (P j) O ∧ AnalyticOnNhd ℂ (Q j) O
  nonzero : ∀ᶠ j in atTop, d j ≠ 0 ∧ δ j ≠ 0
  small : Tendsto (fun j => δ j / d j) atTop (𝓝 0)
  slope : LocalLimit O (fun j z => deriv (P j) z / d j) (fun _ => 1)
  gap : LocalLimit O (fun j z => (Q j z - P j z) / δ j) (fun _ => 1)

variable {O : Set ℂ} {P Q : MapSeq} {d δ : ℕ → ℂ}

lemma Profiles.other_slope (h : Profiles O P Q d δ) :
    LocalLimit O (fun j z => deriv (Q j) z / d j) (fun _ => 1) := by
  have hp : AnalyticLimit O (fun j z => deriv (P j) z / d j) (fun _ => 1) :=
    ⟨analyticOnNhd_const, fun _ _ hk =>
      h.analytic.mono fun _ hj => hj.1.deriv.div_const.mono hk, h.slope⟩
  let G := fun j z => (Q j z - P j z) / δ j
  have hg : AnalyticLimit O G (fun _ => 1) :=
    ⟨analyticOnNhd_const, fun _ _ hk =>
      h.analytic.mono fun _ hj => (hj.2.sub hj.1).div_const.mono hk, h.gap⟩
  apply localLimit_of_joint h.domain analyticOnNhd_const
  intro x hx
  have ht : Tendsto Prod.fst (moving x) atTop := tendsto_fst
  have hx' : Tendsto Prod.snd (moving x) (𝓝 x) := tendsto_snd
  have hh : Tendsto (fun p : ℕ × ℂ => deriv (G p.1) p.2) (moving x) (𝓝 0) := by
    simpa only [dslope_same, deriv_const] using hg.divided h.domain hx ht hx' hx'
  have hv := (hp.joint h.domain hx).add ((h.small.comp ht).mul hh)
  rw [zero_mul, add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [ht.eventually h.analytic, ht.eventually h.nonzero,
    hx'.eventually (h.domain.mem_nhds hx)] with p hj hn hz
  have he : deriv (G p.1) p.2 = (deriv (Q p.1) p.2 - deriv (P p.1) p.2) / δ p.1 :=
    (((hj.2 _ hz).differentiableAt.hasDerivAt.sub
      (hj.1 _ hz).differentiableAt.hasDerivAt).div_const _).deriv
  simp only [Function.comp_apply, he]
  field_simp [hn.1, hn.2]
  ring

lemma Profiles.disk_chart {F : MapSeq} {R ε : ℝ}
    (ha : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) O)
    (hs : LocalLimit O (fun j z => deriv (F j) z / d j) (fun _ => 1))
    (hr : 0 < R) (hk : closedBall 0 (2 * R) ⊆ O) (he : 0 < ε) (he' : ε ≤ 1 / 8) :
    ∀ᶠ j in atTop, AnalyticOverlaps.Field.Chart (normalize (F j) (d j)) R ε := by
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.mp
    (hs _ (isCompact_closedBall _ _) hk) ε he] with j hj hv
  refine ⟨hr, he.le, he', hj.div_const.mono hk, ?_⟩
  intro z hz
  unfold AnalyticOverlaps.Field.normalize
  rw [deriv_div_const]
  rw [← dist_eq_norm, dist_comm]
  exact (hv z hz).le

end HolomorphicOverlaps

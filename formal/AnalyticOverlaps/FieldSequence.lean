import AnalyticOverlaps.FieldAutomatic

/-!
# Logarithmic budgets for arbitrary sequences of small comparisons

The constants are chosen before inspecting the observation heights.
No monotonicity or rate of convergence is required.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {P Q W : MapSeq} {Ω J : Set ℂ} {d r : ℝ}

def observation (W : MapSeq) (x : ℕ → ℂ) (j : ℕ) := ‖W j (x j)‖

structure Observes (W : MapSeq) (x : ℕ → ℂ) (J : Set ℂ) : Prop where
  maximum : ∀ᶠ j : ℕ in atTop, x j ∈ J ∧ 0 < observation W x j ∧
    ∀ y ∈ J, ‖W j y‖ ≤ observation W x j
  tends : Tendsto (observation W x) atTop (𝓝 0)

theorem observations (hJ : IsCompact J) (hsub : J ⊆ closedBall 0 r) (hj : J ⊆ Ω)
    (h : ∀ᶠ j : ℕ in atTop, SmallComparison (P j) (Q j) (W j) Ω J r)
    (hu : TendstoUniformlyOn W (fun _ => 0) atTop J) : ∃ x, Observes W x J := by
  have htotal (j : ℕ) : ∃ x, SmallComparison (P j) (Q j) (W j) Ω J r →
      x ∈ J ∧ 0 < ‖W j x‖ ∧ ∀ y ∈ J, ‖W j y‖ ≤ ‖W j x‖ := by
    by_cases he : SmallComparison (P j) (Q j) (W j) Ω J r
    · obtain ⟨x, hx⟩ := he.maximum hJ hsub hj
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun hx => (he hx).elim⟩
  choose x hx using htotal
  refine ⟨x, h.mono fun j hj => hx j hj, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hu
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h, hu ε he] with j hj hv
  simpa [observation] using hv (x j) (hx j hj).1

def scaleBudget (c : ℕ) (s : ℕ → ℝ) (j : ℕ) := c * height (s j)

lemma scaleBudget_limit {x : ℕ → ℂ} (hx : Observes W x J) {c : ℕ} (hc : 0 < c) :
    Tendsto (scaleBudget c (observation W x)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hc)
    (height_tendsto hx.tends (hx.maximum.mono fun _ hj => hj.2.1))

theorem automatic_budgets (hd : 0 < d) (hr : 0 < r) :
    ∃ (c : ℕ) (b : ℝ), 0 < c ∧ 0 < b ∧ b < 1 ∧
      ∀ (P Q W : MapSeq) (Ω J : Set ℂ),
        IsCompact J → J ⊆ closedBall 0 r → J ⊆ Ω → Ω ⊆ closedBall 0 (2 * r) →
        (∀ᶠ j : ℕ in atTop, SmallComparison (P j) (Q j) (W j) Ω J r) →
        TendstoUniformlyOn W (fun _ => 0) atTop J →
        ∃ x, Observes W x J ∧ ∀ᶠ j : ℕ in atTop,
          Budget (P j) (Q j) (W j) Ω J d b (scaleBudget c (observation W x) j) := by
  obtain ⟨c, hc⟩ := exists_nat_gt (1 + 8 * d / r)
  have hc' : 0 < c := by
    exact_mod_cast lt_trans (by positivity : 0 < 1 + 8 * d / r) hc
  obtain ⟨b, hb, hb', he⟩ := half_root hc'
  refine ⟨c, b, hc', hb, hb', ?_⟩
  intro P Q W Ω J hJ hsub hj hΩ h hu
  obtain ⟨x, hx⟩ := observations hJ hsub hj h hu
  have ht := height_tendsto hx.tends (hx.maximum.mono fun _ hj => hj.2.1)
  refine ⟨x, hx, ?_⟩
  filter_upwards [h, hx.maximum, ht.eventually (eventually_ge_atTop 2)] with j hs hm hh
  exact hs.toBudget hΩ (mem_closedBall_zero_iff.mp (hsub hm.1)) hm.2.1 hm.2.2 hh
    hc.le hc' hb.le hb'.le he

end AnalyticOverlaps.Field

import ConditionalPowers.OriginalReturnGridMass

/-! Exact local dimension bounds the entropy rate of the genuine
compactly supported law from above. A ball is counted through nearby
cells, so grid boundaries carry no exceptional hypothesis. -/

noncomputable section
open Set Real MeasureTheory Metric Filter Topology
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation
open EntropyObservations EntropyLower FibreMeasure GridJump

theorem exact_nonneg {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d : ℝ} (ed : exactLocal μ d) : 0 ≤ d := by
  obtain ⟨x,hx⟩ := ed.exists
  apply ge_of_tendsto hx
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact div_nonneg_of_nonpos (log_nonpos measureReal_nonneg measureReal_le_one)
    (log_neg hr.1 hr.2).le

variable {J : Type} [Fintype J] [DecidableEq J] (μ : Measure (J → ℝ))
  [IsProbabilityMeasure μ] {R T d a : ℝ}

theorem eventual_charge (ht : 0 < T) (ed : exactLocal μ d) (ha : d < a)
    (support : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    ∀ᵐ y ∂μ, ∀ᶠ n : ℕ in atTop,
      exp (-(a*(n*T))) ≤ nearby μ R (n*T) (reading R (n*T) y) := by
  let r (n : ℕ) := exp (-(n*T))
  have ts : Tendsto (fun n : ℕ => n*T) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (b/T))] with n hn
    exact (div_le_iff₀ ht).mp hn
  have tr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ts),
        Eventually.of_forall fun n => exp_pos _⟩
  filter_upwards [ed,μ.support_mem_ae] with x hx hs
  filter_upwards [(hx.comp tr).eventually (gt_mem_nhds ha),
    eventually_gt_atTop 0] with n h hn
  have hlog : log (r n) = -(n*T) := log_exp _
  have neg : log (r n) < 0 := by rw [hlog]; exact neg_neg_of_pos (by positivity)
  have low : 0 < μ.real (ball x (r n)) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hs _ (ball_mem_nhds _ (exp_pos _))).ne'
    (measure_ne_top _ _)
  apply le_trans _ (ball_charge μ support _ x)
  change exp _ ≤ μ.real (ball x (r n))
  rw [←log_le_log_iff (exp_pos _) low,log_exp]
  have e : a * log (r n) < log (μ.real (ball x (r n))) := (div_lt_iff_of_neg neg).mp h
  rw [hlog] at e
  linarith

theorem eventual_ceiling (ht : 0 < T) (hr : 0 ≤ R) (ed : exactLocal μ d)
    (ha : d < a) (support : ∀ᵐ y ∂μ, ‖y‖ ≤ R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, entropy μ (reading R (n*T)) ≤
      (a+ε*Fintype.card J)*(n*T) + 5^Fintype.card J + (2*R+3)^Fintype.card J := by
  let G (n : ℕ) := {y | exp (-(a*(n*T))) ≤ nearby μ R (n*T) (reading R (n*T) y)}
  have h := measure_of_eventually_good μ G (eventual_charge μ ht ed ha support)
    (sub_lt_self 1 he)
  have pos := (exact_nonneg μ ed).trans_lt ha
  filter_upwards [h] with n hn
  have mg : MeasurableSet (G n) := measurableSet_le measurable_const
    ((measurable_of_finite (nearby μ R (n*T))).comp (reading_measurable _ _))
  have bad : μ.real (G n)ᶜ ≤ ε := by
    rw [probReal_compl_eq_one_sub mg]
    linarith
  have hB : 0 ≤ (Fintype.card J : ℝ)*(n*T) := by positivity
  have b := entropy_ceiling μ _ (reading_measurable R (n*T))
    (nearby μ R (n*T)) (nearby_nonneg _ _ _)
    (show 0 ≤ a*(n*T) by positivity) hB
  have c := mul_le_mul_of_nonneg_right bad hB
  have d' := floor_budget J hr (show 0 ≤ n*T by positivity)
  have q := nearby_total μ R (n*T)
  unfold G at c
  linarith only [b,c,d',q]

theorem upper_slope (ht : 0 < T) (hr : 0 ≤ R) (ed : exactLocal μ d)
    (support : ∀ᵐ y ∂μ, ‖y‖ ≤ R) {A : ℝ}
    (bound : ∀ n : ℕ, n*A ≤ entropy μ (reading R (n*T))) :
    A ≤ T*d := by
  by_contra! fail
  have h : d < A/T := (lt_div_iff₀ ht).mpr (by rw [mul_comm]; exact fail)
  obtain ⟨a,hd,ha⟩ := exists_between h
  let ε := (A/T-a)/(Fintype.card J+1)
  have he : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
  have eq : ε*(Fintype.card J+1) = A/T-a := div_mul_cancel₀ _ (by positivity)
  have hp : 0 < A-(a+ε*Fintype.card J)*T :=
    sub_pos.mpr ((lt_div_iff₀ ht).mp (by linarith))
  let K : ℝ := 5^Fintype.card J + (2*R+3)^Fintype.card J
  have ev := eventual_ceiling μ ht hr ed hd support he
  obtain ⟨n,hn,hn'⟩ := (ev.and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (K/(A-(a+ε*Fintype.card J)*T))))).exists
  have big := (div_lt_iff₀ hp).mp hn'
  unfold K at big
  linarith only [big,hn,bound n]

end ConditionalPowers.OriginalReturnInformation

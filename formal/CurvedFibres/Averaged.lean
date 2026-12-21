import CurvedFibres.Switch

/-!
# Switching with an auxiliary parameter

Two applications of Fatou suffice. The estimate in the hypothesis is
uniform only after integration over parameters. The two directions may
use different exponents and unrelated subsequences.
-/

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped ENNReal

namespace CurvedFibres.Cuts

variable {Ω ι A X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MetricSpace Y] [MeasurableSpace Y]
  {T : Cuts Ω ι} {P Q : Measure Ω} {σ : Measure A} {Z : A → Ω → Y} {L : Measure Y}

theorem Densities.measurable_mean [SFinite L] (D : ∀ t, T.Densities Q (Z t) L)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    (P : Measure Ω) (p : ℝ) (n : ℕ) : Measurable fun t => (D t).mean P p n := by
  unfold mean scaledMoment
  refine Finset.measurable_sum _ fun w _ => measurable_const.mul ?_
  exact ((hg n w).pow_const p).lintegral_prod_right'.mul measurable_const

theorem Densities.ae_liminf_of_average [SFinite L] (D : ∀ t, T.Densities Q (Z t) L)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    {p : ℝ} {C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ n, ∫⁻ t, (D t).mean P p n ∂σ ≤ C) :
    ∀ᵐ t ∂σ, ∀ᵐ a ∂P, liminf (fun n =>
      scaledMoment L p (T.radius n (T.label n a))
        ((D t).g n (T.label n a))) atTop < ∞ := by
  have hparam := ae_liminf_lt_top (Densities.measurable_mean D hg P p) hC h
  filter_upwards [hparam] with t ht
  let F (n : ℕ) (w : ι) := scaledMoment L p (T.radius n w) ((D t).g n w)
  have hfatou := lintegral_liminf_le (μ := P) (fun n => T.measurable_label_value n (F n))
  apply ae_lt_top (Measurable.liminf (fun n => T.measurable_label_value n (F n)))
  refine (hfatou.trans_lt ?_).ne
  simp only [T.lintegral_label_value]
  exact ht

variable [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [BorelSpace Y] [ProperSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  [IsLocallyFiniteMeasure L] [L.IsOpenPosMeasure]
  [IsFiniteMeasure Q] {x : Ω → X}

/-- A single, integrated, switched estimate controls all open windows
for almost every parameter. -/
theorem ae_tests_of_average (D : ∀ t, T.Densities Q (Z t) L)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    (hx : T.Fits x) (hz : ∀ t, T.Fits (Z t))
    (hX : Measurable x) (hZ : ∀ t, Measurable (Z t))
    (hac : ∀ t, P.map (Z t) ≪ L)
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C < ∞)
    (hm : ∀ n, ∫⁻ t, (D t).mean P p n ∂σ ≤ C) :
    ∀ᵐ t ∂σ, OpenTests (P.map fun a => (Z t a, x a)) (Q.map fun a => (Z t a, x a)) := by
  filter_upwards [Densities.ae_liminf_of_average D hg hC hm] with t ht
  intro U hU E hE hzero
  rw [Measure.map_apply ((hZ t).prodMk hX) (hE.prod hU.measurableSet)] at hzero ⊢
  exact (D t).transfer hx (hz t) (hZ t) (hac t) hp ht hU hE hzero

variable [IsFiniteMeasure P] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]

/-- The two conclusions of the weight comparison, including the order
of the two almost-everywhere quantifiers from Sections 5 and 6. -/
theorem compare_ae (D : ∀ t, T.Densities Q (Z t) L)
    (D' : ∀ t, T.Densities P (Z t) L)
    (hg : ∀ n w, Measurable fun u : A × Y => (D u.1).g n w u.2)
    (hg' : ∀ n w, Measurable fun u : A × Y => (D' u.1).g n w u.2)
    (hx : T.Fits x) (hz : ∀ t, T.Fits (Z t))
    (hX : Measurable x) (hZ : ∀ t, Measurable (Z t))
    {p p' : ℝ} (hp : 1 < p) (hp' : 1 < p')
    {C C' : ℝ≥0∞} (hC : C < ∞) (hC' : C' < ∞)
    (hm : ∀ n, ∫⁻ t, (D t).mean P p n ∂σ ≤ C)
    (hm' : ∀ n, ∫⁻ t, (D' t).mean Q p' n ∂σ ≤ C') :
    ∀ᵐ t ∂σ, P.map (Z t) ≪ Q.map (Z t) ∧ Q.map (Z t) ≪ P.map (Z t) ∧
    ∀ᵐ z ∂P.map (Z t), ((P.map fun a => (Z t a, x a)).condKernel z).support =
                    ((Q.map fun a => (Z t a, x a)).condKernel z).support := by
  filter_upwards [ae_tests_of_average D hg hx hz hX hZ
      (fun t => (D' t).map_ac (hZ t)) hp hC hm,
    ae_tests_of_average D' hg' hx hz hX hZ
      (fun t => (D t).map_ac (hZ t)) hp' hC' hm'] with t h h'
  have ha := h.fst_ac
  have hb := h'.fst_ac
  have hs := support_eq_of_openTests h h'
  have heq (R : Measure Ω) : (R.map fun a => (Z t a, x a)).fst = R.map (Z t) :=
    Measure.map_map measurable_fst ((hZ t).prodMk hX)
  rw [heq, heq] at ha hb
  rw [heq] at hs
  exact ⟨ha, hb, hs⟩

end CurvedFibres.Cuts

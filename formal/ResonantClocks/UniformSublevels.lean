import ResonantClocks.SlopeInduction

/-! Exponential form for compact families, followed by a power bound
on the whole interval of thresholds. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : (∀ i, E i) → P →L[ℝ] ℝ}

omit [DecidableEq I] in
theorem compact_exponential (hf : ∀ i, (D i).Full) {Ω K : Set (∀ i, E i)} {T : Set P}
    (hΩ : IsPreconnected Ω) (hf' : AnalyticOnNhd ℝ f Ω)
    (hK : IsCompact K) (hk : K ⊆ Ω) (hT : IsCompact T)
    (hnz : ∀ p ∈ T, ∃ y ∈ Ω, f y p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ p ∈ T, ‖p‖ ≤ 1 →
      (law D).real {x ∈ K | ‖f x p‖ ≤ exp (-t)} ≤ exp (-(c*t)) := by
  classical
  have h : Controls (law D) f (T ×ˢ K) := by
    apply compact_bound (hT.prod hK)
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain ⟨n,m,hm⟩ := initial_jet hΩ hf' (hk hx) (hnz p hp)
    exact jet_bound D hf (hf' x (hk hx)) m hm
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with t ht
  intro p hp hp'
  apply le_trans _ (ht p hp')
  exact measureReal_mono (fun _ hx => ⟨⟨hp,hx.1⟩,hx.2⟩)

theorem power_of_exponential {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {B : Type*} (S : B → ℝ → Set Z)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t : ℝ in atTop, ∀ b, μ.real (S b (exp (-t))) ≤ exp (-(c*t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ b, ∀ u : ℝ, 0 < u → μ.real (S b u) ≤ C * u^c := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let M := max 0 T
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨exp (c*M),exp_pos _,?_⟩
  intro b u hu
  rw [Real.rpow_def_of_pos hu]
  by_cases ht : T ≤ -log u
  · have hv := hT (-log u) ht b
    rw [neg_neg,exp_log hu,mul_neg,neg_neg,mul_comm c] at hv
    exact hv.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))
  · push Not at ht
    apply le_trans measureReal_le_one
    rw [← exp_add,one_le_exp_iff]
    have hl : -log u ≤ M := ht.le.trans (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_left hl hc.le]

end ResonantClocks.Sublevel

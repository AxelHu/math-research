import ConditionalPowers.GPMultiplicity

/-! Upper count envelopes and their dependence on the direction.
Closed source windows have compact projected incidence graphs. -/

noncomputable section
set_option maxHeartbeats 160000
namespace SliceOscillations.Envelope

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation


def shadow (U : Set ℂ) {n : ℕ} (w : Word n) : Set (Circle × ℝ) :=
  {p | w ∈ hit p.1 p.2 U n}

theorem compact_shadow {U : Set ℂ} (cl : IsClosed U) {n : ℕ} (w : Word n) :
    IsCompact (shadow U w) := by
  let p : Circle × ℂ → Circle × ℝ := fun q => (q.1,project q.1 q.2)
  have cont : Continuous p := continuous_fst.prodMk (Complex.continuous_re.comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))
  have eq : shadow U w = p '' ((univ : Set Circle) ×ˢ (cell w ∩ U)) := by
    ext ⟨v,y⟩
    constructor
    · intro h
      obtain ⟨z,⟨⟨_,hz⟩,hu⟩,hc⟩ := mem_hit.mp (show w ∈ hit v y U n from h)
      exact ⟨(v,z),⟨mem_univ _,hc,hu⟩,Prod.ext rfl hz⟩
    rintro ⟨⟨a,z⟩,⟨_,hc,hu⟩,eq⟩
    rw [← eq]
    change w ∈ hit a (project a z) U n
    exact mem_hit.mpr ⟨z,⟨⟨GPBranchCount.inside w hc,rfl⟩,hu⟩,hc⟩
  rw [eq]
  exact (isCompact_univ.prod ((GPConditionalSupport.compact w).inter_right cl)).image cont

def term (v : Circle) (U : Set ℂ) (y : ℝ) {n : ℕ} (w : Word n) :=
  (shadow U w).indicator (fun _ => weight n) (v,y)

theorem sum_terms (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :
    localBudget v U n y = ∑ w : Word n, term v U y w := by
  classical
  have eq : hit v y U n = Finset.univ.filter (fun w : Word n => (v,y) ∈ shadow U w) := by
    ext w
    simp only [shadow,Finset.mem_filter,Finset.mem_univ,true_and,mem_setOf_eq]
  simp only [localBudget,GPBranchCount.count,eq,term,Set.indicator,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_comm (weight n)]

theorem measurable_high {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {a : X → Circle} {b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    {U : Set ℂ} (cl : IsClosed U) :
    Measurable (fun p => high (a p) (b p) U) := by
  have h (n : ℕ) : Measurable (fun p => localBudget (a p) U n (b p)) := by
    let g (w : Word n) := ((fun p => (a p,b p)) ⁻¹' shadow U w).indicator (fun _ => weight n)
    have eq : (fun p => localBudget (a p) U n (b p)) =
        fun p => ∑ w : Word n, g w p := by
      funext p
      simp only [g,Set.indicator,mem_preimage]
      exact sum_terms (a p) U n (b p)
    rw [eq]
    exact Finset.measurable_sum _ (fun w _ =>
      measurable_const.indicator (((compact_shadow cl w).isClosed.preimage
        (ha.prodMk hb)).measurableSet))
  exact Measurable.limsup h

theorem measurable_slice (v : Circle) {U : Set ℂ} (cl : IsClosed U) :
    Measurable (fun y => high v y U) :=
  measurable_high (a := fun _ : ℝ => v) (b := id) continuous_const continuous_id cl

def intensity (v : Circle) := ∫⁻ y, high v y univ

theorem measurable_intensity {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] {a : X → Circle} (ha : Continuous a) :
    Measurable (fun p => intensity (a p)) :=
  (measurable_high (ha.comp (continuous_fst : Continuous (@Prod.fst X ℝ))) continuous_snd
    isClosed_univ).lintegral_prod_right'

theorem bound (v : Circle) : intensity v ≤ 50 := by
  have h := (GPCountUpper.upper v).mono fun _ e => e.1
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
  have low := Measure.lintegral_rnDeriv_le (μ := sigma v) (ν := volume)
  rw [measure_univ] at low
  exact (mul_le_mul_of_nonneg_left low (zero_le _)).trans_eq (mul_one _)

theorem finite (v : Circle) : intensity v ≠ ∞ :=
  ne_top_of_le_ne_top (by norm_num) (bound v)

end SliceOscillations.Envelope

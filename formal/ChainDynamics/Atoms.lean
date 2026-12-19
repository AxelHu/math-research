import AnalyticSpectrum.Uncross.Iteration
import AnalyticSpectrum.Uncross.Trim
import AnalyticSpectrum.Uncross.Weights

/-! The quantitative crossing bound requires only measurable
incomparability. A crossing-free probability has finitely many atoms
carrying its entire mass, even without a topology on the lattice. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open MeasureTheory Filter Finset

variable {X : Type*} [Lattice X] [MeasurableSpace X] (D : Dimension X)

theorem measurable_crossing_bound (op : Operations X) (μ : ProbabilityMeasure X)
    (hm : MeasurableSet (crossings X)) (hd : Measurable D.dim) [OrderTop X] :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤
      (∫ x, D.budget x ∂(μ : Measure X)) - ∫ x, D.budget x ∂(op.uncross μ : Measure X) := by
  rw [D.budget_drop op μ (D.budget_test hd) (D.score_test hd)]
  let ρ := (μ : Measure X).prod (μ : Measure X)
  obtain ⟨hi, he⟩ := D.expected_gain op μ (D.score_test hd)
  have h : (crossings X).indicator (fun _ => (1 : ℝ)) ≤ D.gain := by
    intro z
    by_cases hz : z ∈ crossings X
    · rw [Set.indicator_of_mem hz]
      exact D.one_le_gain hz
    · rw [Set.indicator_of_notMem hz]
      exact D.gain_nonneg z
  have hb := integral_mono ((integrable_const (μ := ρ) (1 : ℝ)).indicator hm) hi h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb.trans_eq he

omit [MeasurableSpace X] in
theorem eq_of_comparable {x y : X} (h : x ≤ y ∨ y ≤ x) (he : D.dim x = D.dim y) :
    x = y := by
  rcases h with h | h
  · exact h.eq_of_not_lt fun hlt => (D.strict hlt).ne he
  · exact (h.eq_of_not_lt fun hlt => (D.strict hlt).ne he.symm).symm

theorem measurable_crossings (op : Operations X) (hd : Measurable D.dim) :
    MeasurableSet (crossings X) := by
  have h : crossings X = {z : X × X | D.dim (z.1 ⊓ z.2) < D.dim z.1} ∩
      {z : X × X | D.dim (z.1 ⊓ z.2) < D.dim z.2} := by
    ext z
    constructor
    · intro hz
      exact ⟨D.strict (lt_of_le_of_ne inf_le_left (fun he => hz (Or.inl (inf_eq_left.mp he)))),
        D.strict (lt_of_le_of_ne inf_le_right (fun he => hz (Or.inr (inf_eq_right.mp he))))⟩
    · rintro ⟨h₁, h₂⟩ (hxy | hyx)
      · exact (show D.dim (z.1 ⊓ z.2) < D.dim z.1 from h₁).ne
          (congrArg D.dim (inf_eq_left.mpr hxy))
      · exact (show D.dim (z.1 ⊓ z.2) < D.dim z.2 from h₂).ne
          (congrArg D.dim (inf_eq_right.mpr hyx))
  rw [h]
  exact (measurableSet_lt (hd.comp op.meet) (hd.comp measurable_fst)).inter
    (measurableSet_lt (hd.comp op.meet) (hd.comp measurable_snd))

theorem measurable_diagonal (hm : MeasurableSet (crossings X)) (hd : Measurable D.dim) :
    MeasurableSet {z : X × X | z.1 = z.2} := by
  have h : {z : X × X | z.1 = z.2} = (crossings X)ᶜ ∩
      {z : X × X | D.dim z.1 = D.dim z.2} := by
    ext z
    change z.1 = z.2 ↔ ¬¬(z.1 ≤ z.2 ∨ z.2 ≤ z.1) ∧ D.dim z.1 = D.dim z.2
    constructor
    · intro he
      exact ⟨fun h' => h' (Or.inl he.le), congrArg D.dim he⟩
    · rintro ⟨hc, he⟩
      exact D.eq_of_comparable (not_not.mp hc) he
  rw [h]
  exact hm.compl.inter (measurableSet_eq_fun (hd.comp measurable_fst) (hd.comp measurable_snd))

theorem measurable_singletons (hm : MeasurableSet (crossings X)) (hd : Measurable D.dim) :
    MeasurableSingletonClass X := by
  constructor
  intro x
  have h : ({x} : Set X) = (fun y => (x, y)) ⁻¹' (crossings X)ᶜ ∩
      D.dim ⁻¹' {D.dim x} := by
    ext y
    constructor
    · rintro rfl
      exact ⟨fun h => h (Or.inl le_rfl), rfl⟩
    · rintro ⟨hc, hn⟩
      have he : D.dim y = D.dim x := hn
      have hxy : x ≤ y ∨ y ≤ x := by
        by_contra hbad
        exact hc hbad
      exact (D.eq_of_comparable hxy he.symm).symm
  rw [h]
  exact (hm.compl.preimage (measurable_const.prodMk measurable_id)).inter
    (hd (measurableSet_singleton _))

variable [OrderTop X]

include D in
theorem atomic_flag (μ : ProbabilityMeasure X)
    (hc : ∀ᵐ z ∂(μ : Measure X).prod (μ : Measure X), z.1 ≤ z.2 ∨ z.2 ≤ z.1) :
    ∃ s : Finset X, Ordered (s : Set X) ∧ (s : Set X) ∈ ae (μ : Measure X) ∧
      ∀ x ∈ s, 0 < (μ : Measure X) {x} := by
  classical
  let m := (μ : Measure X)
  let S := {x | 0 < m {x}}
  have ho : Ordered S := by
    intro x hx y hy
    by_contra h
    have hsub : ({x} : Set X) ×ˢ ({y} : Set X) ⊆ {z : X × X | ¬(z.1 ≤ z.2 ∨ z.2 ≤ z.1)} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change a = x at ha
      change b = y at hb
      subst a b
      exact h
    have hz := measure_mono_null hsub (ae_iff.mp hc)
    rw [Measure.prod_prod] at hz
    exact mul_ne_zero (show 0 < m {x} from hx).ne' (show 0 < m {y} from hy).ne' hz
  have hfib : ∀ᵐ x ∂m, 0 < m (D.dim ⁻¹' {D.dim x}) := by
    have h (n : ℕ) : ∀ᵐ x ∂m, D.dim x = n → 0 < m (D.dim ⁻¹' {n}) := by
      by_cases hz : m (D.dim ⁻¹' {n}) = 0
      · apply ae_iff.mpr
        apply measure_mono_null _ hz
        intro x hx
        change D.dim x = n
        by_contra hne
        exact hx (fun he => (hne he).elim)
      · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr hz
    filter_upwards [ae_all_iff.mpr h] with x hx
    exact hx (D.dim x) rfl
  have hfull : S ∈ ae m := by
    filter_upwards [hfib, Measure.ae_ae_of_ae_prod hc] with x hx hxy
    have hle : (D.dim ⁻¹' {D.dim x}) ≤ᵐ[m] ({x} : Set X) := by
      filter_upwards [hxy] with y hy
      intro he
      have he' : D.dim y = D.dim x := he
      exact (D.eq_of_comparable hy he'.symm).symm
    exact hx.trans_le (measure_mono_ae hle)
  let s := (ho.finite D).toFinset
  have he : (s : Set X) = S := Set.Finite.coe_toFinset _
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [he]
    exact ho
  · rw [he]
    exact hfull
  · intro x hx
    have hx' : x ∈ (s : Set X) := hx
    rw [he] at hx'
    exact hx'

end AnalyticSpectrum.Uncross.Dimension

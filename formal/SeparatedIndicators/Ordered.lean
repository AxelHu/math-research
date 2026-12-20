import ThreeIndicators.HigherBound

/-! The ordered upper bound on the actual measurable test model, for real q > 1. -/

noncomputable section
namespace SeparatedIndicators
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι Ω : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℝ}
variable {w h : ι → ℝ} {T : ι → Set Ω}

def tailWeight (w h : ι → ℝ) (i : ι) := weight w h (remaining 1 i)

def factor (p : ℝ) (w h : ι → ℝ) (i : ι) := (tailWeight w h i / h i)^p⁻¹

def ordered (w h : ι → ℝ) := ∑ i, tailWeight w h i / h i

theorem tail_nonneg (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (i : ι) :
    0 ≤ tailWeight w h i := weight_nonneg hw hh _

theorem factor_eq (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (i : ι) (p : ℝ) :
    factor p w h i * (h i)^p⁻¹ = (tailWeight w h i)^p⁻¹ := by
  rw [factor,Real.div_rpow (tail_nonneg hw hh i) (hh i).le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hh i) _).ne']

theorem tail_integral (hp : 0 < p) (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (hT : ∀ i, MeasurableSet (T i)) :
    mixedRoot μ p w h T ≤ ∑ i, factor p w h i * amount μ p h T (i,remaining 1 i) := by
  let L := fun i => (chosen T 1 i).indicator (fun _ => (tailWeight w h i)^p⁻¹)
  have hi (i) : Integrable (L i) μ :=
    (integrable_const _).indicator (available_measurable hT _)
  have hL (ω : Ω) (i) : 0 ≤ L i ω := by
    by_cases ha : ω ∈ chosen T 1 i
    · rw [show L i ω = _ from Set.indicator_of_mem ha _]
      exact Real.rpow_nonneg (tail_nonneg hw hh _) _
    · simp [L,ha]
  have hω (ω) : (weight w h (active T ω))^p⁻¹ ≤ ∑ i, L i ω := by
    by_cases he : active T ω = ∅
    · rw [he,weight,sum_empty,Real.zero_rpow (inv_pos.mpr hp).ne']
      exact sum_nonneg fun i _ => hL ω i
    have hn := nonempty_iff_ne_empty.mpr he
    let i := (active T ω).min' hn
    have hs : active T ω ⊆ remaining 1 i := fun j hj =>
      (mem_remaining 1 i j).mpr (min'_le _ _ hj)
    have hc : ω ∈ chosen T 1 i := ⟨min'_mem _ hn,hs⟩
    have hm : weight w h (active T ω) ≤ tailWeight w h i :=
      sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (mul_pos (hw j) (hh j)).le)
    apply le_trans _ (single_le_sum (f := fun j => L j ω) (fun j _ => hL ω j) (mem_univ i))
    simp only [L,Set.indicator_of_mem hc]
    exact Real.rpow_le_rpow (weight_nonneg hw hh _) hm (inv_pos.mpr hp).le
  have hsum : Integrable (fun ω => ∑ i, L i ω) μ := integrable_finset_sum _ fun i _ => hi i
  unfold mixedRoot
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (weight_nonneg hw hh _) _)
    hsum (Filter.Eventually.of_forall hω)) ?_
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold L chosen
  rw [integral_indicator_const _ (available_measurable hT _),smul_eq_mul,
    amount,← mul_assoc,factor_eq hw hh i p,mul_comm]

theorem ordered_bound (hpq : p.HolderConjugate q) (hw : ∀ i, 0 < w i)
    (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ q h T)) :
    (objective μ p q w h T / sSup (costs μ q h T))^((q-1)⁻¹) ≤ ordered w h := by
  let b := fun i => amount μ p h T (i,remaining 1 i)
  let c := factor p w h
  have hb (i) : 0 ≤ b i :=
    mul_nonneg (Real.rpow_nonneg (hh i).le _) measureReal_nonneg
  have hc (i) : 0 ≤ c i :=
    Real.rpow_nonneg (div_nonneg (tail_nonneg hw hh i) (hh i).le) _
  have hm := mixedRoot_nonneg μ p T hw hh
  have ht : mixedRoot μ p w h T ≤ ∑ i, c i*b i := tail_integral hpq.pos hw hh hT
  have hD : ∑ i, (1:ℝ) * (b i)^q ≤ sSup (costs μ q h T) := by
    simp only [one_mul,b]
    rw [spend_eq μ T 1 hpq hh]
    exact le_csSup (costs_bounded μ T hh hpq.symm.pos) (chosen_cost μ q h hT 1)
  rw [objective_eq]
  refine le_trans (Real.rpow_le_rpow
    (div_nonneg (Real.rpow_nonneg hm _) hd.le)
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hm ht hpq.symm.nonneg) hd.le)
    (inv_nonneg.mpr hpq.symm.sub_one_pos.le)) ?_
  refine le_trans (weighted_holder univ c b (fun _ => 1) hpq (fun _ _ => zero_lt_one)
    (fun i _ => hb i) (hm.trans ht) hd rfl hD) ?_
  apply sum_le_sum
  intro i _
  rw [Real.one_rpow,div_one,abs_of_nonneg (hc i)]
  exact (Real.rpow_inv_rpow (div_nonneg (tail_nonneg hw hh i) (hh i).le) hpq.ne_zero).le

end SeparatedIndicators

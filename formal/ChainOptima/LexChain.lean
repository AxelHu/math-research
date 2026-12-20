import ChainOptima.ChainGap

/-! Small positive perturbations select exactly the lexicographically
optimal chains. The bound is uniform over directions of bounded mass. -/

noncomputable section
namespace ChainOptima

open SharpChain

open MeasureTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] [PartialOrder α]
    {μ ν : Measure α} {T : Finset α} {e : ℝ}

def BestChain (μ : Measure α) (T : Finset α) : Prop :=
  LinearSet T ∧ μ.real (T : Set α)ᶜ = chainDistance μ

def LexChain (μ ν : Measure α) (T : Finset α) : Prop :=
  BestChain μ T ∧ ∀ U, BestChain μ U → ν.real (T : Set α)ᶜ ≤ ν.real (U : Set α)ᶜ

structure DistanceGap (μ : Measure α) (e : ℝ) : Prop where
  pos : 0 < e
  attained : ∃ T, BestChain μ T
  gap : ∀ U : Finset α, LinearSet U →
    μ.real (U : Set α)ᶜ < chainDistance μ + e → BestChain μ U

theorem BestChain.compare (h : BestChain μ T) (U : Finset α) (hu : LinearSet U) :
    μ.real (T : Set α)ᶜ ≤ μ.real (U : Set α)ᶜ :=
  h.2.trans_le (distance_le _ _ hu)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ≥0}

omit [PartialOrder α] in
theorem pair_real (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ≥0) (E : Set α) :
    (a • μ + b • ν).real E = a * μ.real E + b * ν.real E := by
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]

theorem DistanceGap.select (h : DistanceGap μ e) (hb : 0 < (b:ℝ))
    (hs : (b:ℝ) * ν.real Set.univ < (a:ℝ)*e)
    (ht : BestChain (a • μ + b • ν) T) : LexChain μ ν T := by
  obtain ⟨V,hV⟩ := h.attained
  have hT : BestChain μ T := by
    apply h.gap _ ht.1
    have hc := ht.compare V hV.1
    rw [pair_real,pair_real,hV.2] at hc
    have hm := mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := ν) (Set.subset_univ (V : Set α)ᶜ)) hb.le
    have hp : 0 ≤ (b:ℝ) * ν.real (T : Set α)ᶜ := mul_nonneg hb.le ENNReal.toReal_nonneg
    apply lt_of_mul_lt_mul_left _ a.coe_nonneg
    rw [mul_add]
    linarith only [hc,hm,hp,hs]
  refine ⟨hT,?_⟩
  intro U hU
  have hc := ht.compare U hU.1
  rw [pair_real,pair_real,hU.2,hT.2] at hc
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hc) hb

theorem DistanceGap.keep (h : DistanceGap μ e) (hs : (b:ℝ) * ν.real Set.univ ≤ (a:ℝ)*e)
    (ht : LexChain μ ν T) : BestChain (a • μ + b • ν) T := by
  refine ⟨ht.1.1,le_antisymm (le_csInf (outside_nonempty _) ?_) (distance_le _ _ ht.1.1)⟩
  rintro _ ⟨U,hU,rfl⟩
  rw [pair_real,pair_real,ht.1.2]
  rcases lt_or_ge (μ.real (U : Set α)ᶜ) (chainDistance μ + e) with hb|hb
  · have hU' := h.gap U hU hb
    rw [hU'.2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.2 U hU') b.coe_nonneg)
  have hl := mul_le_mul_of_nonneg_left hb a.coe_nonneg
  rw [mul_add] at hl
  have hm := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := ν) (Set.subset_univ (T : Set α)ᶜ)) b.coe_nonneg
  have hp : 0 ≤ (b:ℝ) * ν.real (U : Set α)ᶜ := mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg
  linarith only [hl,hm,hp,hs]

end ChainOptima

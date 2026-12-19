import MultiplicativeConvolutions.FairBitCoarsenedInformation
import MultiplicativeConvolutions.StationarySampledLabels

/-! Deterministic coarsening cannot improve a fair bit's information. -/
noncomputable section
namespace MultiplicativeConvolutions.FairBitNesting
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyRefinement
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteObservationCoarsening
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.StationarySampledLabels
open scoped Classical BigOperators ENNReal

variable {A C : Type*} [Fintype A] [Fintype C]

theorem fair_bit_information_monotone (p q : A→ℝ) (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a)
    (c : A→C) :
    fairBitInformation (pushWeight p c) (pushWeight q c)≤fairBitInformation p q := by
  have hNon (a : A) (b : Bool) : 0≤fairBitJoint p q a b := by
    cases b
    · exact div_nonneg (hq a) (by norm_num)
    · exact div_nonneg (hp a) (by norm_num)
  have h := conditionalEntropy_le_coarsen (fairBitJoint p q) hNon c
  have hC : coarsenJoint (fairBitJoint p q) c=fairBitJoint (pushWeight p c) (pushWeight q c) := by
    funext v b
    cases b <;> simp only [coarsenJoint,fairBitJoint,Bool.false_eq_true,if_false,if_true,
      pushWeight,div_eq_mul_inv,Finset.sum_filter,Finset.sum_mul] <;>
      refine Finset.sum_congr rfl fun i _=>?_
    all_goals
      by_cases h : c i=v
      · simp [h]
      · simp [h,Ne.symm h]
  rw [hC] at h
  exact sub_le_sub_left h _

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype C] in
theorem obsWeight_map_coarse (Q : Measure X) [IsFiniteMeasure Q] (f : X→A) (hf : Measurable f)
    (g : X→C) (c : A→C) (h : ∀ᵐ x ∂Q,g x=c (f x)) :
    obsWeight Q g=pushWeight (obsWeight Q f) c := by
  funext v
  have he : obsWeight Q g v=obsWeight Q (c ∘ f) v := by
    unfold obsWeight
    congr 1
    apply measure_congr
    filter_upwards [h] with x hx
    change (g x=v)=(c (f x)=v)
    rw [hx]
  rw [he,weight_of_finite_preimage Q f hf c v,pushWeight,Finset.sum_filter]

theorem actual_fair_bit_nesting (Q : Measure X) [IsFiniteMeasure Q] (f g : X→A)
    (hf : Measurable f) (hg : Measurable g) (f₀ g₀ : X→C) (c : A→C)
    (hF : ∀ᵐ x ∂Q,f₀ x=c (f x)) (hG : ∀ᵐ x ∂Q,g₀ x=c (g x)) :
    fairBitInformation (obsWeight Q f₀) (obsWeight Q g₀)≤fairBitInformation (obsWeight Q f) (obsWeight Q g) := by
  rw [obsWeight_map_coarse Q f hf f₀ c hF,obsWeight_map_coarse Q g hg g₀ c hG]
  exact fair_bit_information_monotone _ _ (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) c

end MultiplicativeConvolutions.FairBitNesting

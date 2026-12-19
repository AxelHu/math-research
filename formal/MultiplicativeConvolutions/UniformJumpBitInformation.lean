import MultiplicativeConvolutions.FairBitCoarsenedInformation

/-! The lower bit-information constant depends only on the separation,
not on the scale-dependent size of the readout alphabet. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformJumpBitInformation

universe u
open Set Real
open MultiplicativeConvolutions.BinaryObservationGap
open MultiplicativeConvolutions.FiniteObservationCoarsening
open MultiplicativeConvolutions.FiniteMaximumAgreement
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open scoped Classical BigOperators

theorem fairBitInformation_uniform_in_alphabet {δ : ℝ} (hδ : 0<δ) :
    ∃ c : ℝ,0<c ∧ ∀ (A : Type u) [Fintype A] (p q : A→ℝ), (∀ a,0≤p a) → (∀ a,0≤q a) →
      (∑ a,p a=1) → (∑ a,q a=1) → δ≤remainderMass p q → c≤fairBitInformation p q := by
  obtain ⟨c,hc,hGap⟩ := uniform_binaryMixtureGap hδ
  refine ⟨c,hc,?_⟩
  intro A _ p q hp hq hp₁ hq₁ hRem
  let S := Finset.univ.filter (fun a=>q a≤p a)
  let a₀ := ∑ a∈S,p a
  let b₀ := ∑ a∈S,q a
  have hAB : remainderMass p q=a₀-b₀ := remainderMass_detectingLabels p q
  have ha : a₀∈Icc (0:ℝ) 1 := ⟨Finset.sum_nonneg (fun a _=>hp a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _=>hp a)).trans_eq hp₁⟩
  have hb : b₀∈Icc (0:ℝ) 1 := ⟨Finset.sum_nonneg (fun a _=>hq a),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _=>hq a)).trans_eq hq₁⟩
  have hh : δ≤|a₀-b₀| := by rw [←hAB,abs_of_nonneg (remainderMass_nonneg p q)]; exact hRem
  have hJF (a b) : 0≤fairBitJoint p q a b := by cases b; exact div_nonneg (hq a) (by norm_num); exact div_nonneg (hp a) (by norm_num)
  have hD := conditionalEntropy_le_coarsen (fairBitJoint p q) hJF (fun x=>decide (x∈S))
  have hQ : coarsenJoint (fairBitJoint p q) (fun x=>decide (x∈S))=
      fairBitJoint (bernoulliWeight a₀) (bernoulliWeight b₀) := by
    funext x b
    cases b
    · unfold coarsenJoint fairBitJoint
      simp only [Bool.false_eq_true,if_false]
      rw [←selectedMass q S hq₁ x]
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    · unfold coarsenJoint fairBitJoint
      simp only [if_true]
      rw [←selectedMass p S hp₁ x]
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
  rw [hQ] at hD
  calc
    c ≤ binaryMixtureGap a₀ b₀ := hGap a₀ ha b₀ hb hh
    _ = fairBitInformation (bernoulliWeight a₀) (bernoulliWeight b₀) := (fairBit_binaryInformation a₀ b₀ ha hb).symm
    _ ≤ fairBitInformation p q := sub_le_sub_left hD _


end MultiplicativeConvolutions.UniformJumpBitInformation

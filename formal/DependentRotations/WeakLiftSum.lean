import DependentRotations.WeakLiftProduct

/-!
# A finite sum of coordinate lifts with one pair per summand
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}

theorem BracketLift.add {P Q : (E →L[ℝ] E) → (E →L[ℝ] E)} {q r : ℕ}
    (hP : BracketLift ρ H q P) (hQ : BracketLift ρ H r Q) :
    BracketLift ρ H (q+r) (fun U => P U + Q U) := by
  obtain ⟨A,ha,hP⟩ := hP
  obtain ⟨B,hb,hQ⟩ := hQ
  have hs : A+B ≤ A+B+A*B := le_add_of_nonneg_right (mul_nonneg ha hb)
  have ha' := (le_add_of_nonneg_right hb : A ≤ A+B).trans hs
  have hb' := (le_add_of_nonneg_left ha : B ≤ A+B).trans hs
  refine ⟨A+B+A*B,ha.trans ha',fun U hu => ?_⟩
  obtain ⟨l,hl,hx,hu₁,he⟩ := hP U hu
  obtain ⟨m,hm,hy,hu₂,hf⟩ := hQ U hu
  refine ⟨l ++ m,?_,?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hl hm
  · exact (hx.mono (mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg _))).append
      (hy.mono (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)))
  · rw [append_brackets]
    apply (displacement_mul_le ρ _ _).trans
    apply (add_le_add hu₁ hu₂).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  · rw [append_brackets]
    exact product_linear_error ha hb (norm_nonneg _) hu hu₁ hu₂ he hf

theorem coordinate_sum_lift {ι : Type*} (Z : ι → E →L[ℝ] E)
    (hZ : ∀ i, Z i ∈ tangentBrackets ρ H) (φ : ι → (E →L[ℝ] E) →L[ℝ] ℝ)
    (s : Finset ι) :
    BracketLift ρ H s.card (fun U => ∑ i ∈ s, φ i U • Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_lift ρ H
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Nat.add_comm s.card]
    exact (coordinate_lift (hZ i) (φ i)).add ih

end DependentRotations.Mixing

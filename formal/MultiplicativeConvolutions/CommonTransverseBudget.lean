import MultiplicativeConvolutions.CompactStrictReadout

/-! A single finite coefficient budget contains an arbitrary readout and all
of its real orthogonal line erasures. No compactness assumption on the set of
raw observations is needed. -/
noncomputable section
namespace MultiplicativeConvolutions.CommonTransverseBudget
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MultiplicativeConvolutions.TransverseProjectionFamily
open scoped Classical BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))

theorem exists_common_budget : ∃ B : ℕ, ∃ A : Budget (J:=J) C B,A.val=P ∧
    ∀ z : J→ℝ,(∃ j,0 < |z j|)→∃ R : Budget (J:=J) C B,R.val=projectedObservation P (transverse z) := by
  have hD (i : I) : 0≤(C i).D := by
    simpa using (C i).diameter_bound _ (C i).center_mem _ (C i).center_mem
  have hpos (j : J) : 0≤diameterBudget P C j := Finset.sum_nonneg fun i _=>mul_nonneg (abs_nonneg _) (hD i)
  let S := ∑ j,diameterBudget P C j
  have hS : 0≤S := Finset.sum_nonneg fun j _=>hpos j
  obtain ⟨B,hB⟩ := exists_nat_ge (2*S)
  have hOrig (j : J) : diameterBudget P C j≤B :=
    (Finset.single_le_sum (fun k _=>hpos k) (Finset.mem_univ j)).trans (by linarith only [hS,hB])
  refine ⟨B,⟨P,hOrig⟩,rfl,?_⟩
  rintro z ⟨k,hk⟩
  refine ⟨⟨projectedObservation P (transverse z),fun j=>?_⟩,rfl⟩
  change (∑ i, |∑ l,transverse z j l*P l i| *(C i).D)≤B
  calc
    _ ≤ ∑ i,∑ l,2*(|P l i| *(C i).D) := Finset.sum_le_sum fun i _=>by
      have h₀ (l : J) : |transverse z j l*P l i|≤2* |P l i| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (transverse_entry_abs z (squareMass_pos z k hk) j l) (abs_nonneg _)
      have h : |∑ l,transverse z j l*P l i|≤∑ l,2* |P l i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _=>h₀ l)
      apply (mul_le_mul_of_nonneg_right h (hD i)).trans_eq
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _=>mul_assoc _ _ _
    _ = 2*S := by rw [Finset.sum_comm];simp only [←Finset.mul_sum, S, diameterBudget]
    _ ≤ _ := hB

end MultiplicativeConvolutions.CommonTransverseBudget

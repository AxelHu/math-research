import ConditionalPowers.TubeGridLabels
import ConditionalPowers.MeasureTubeExtraction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Set
open scoped NNReal ENNReal
namespace ConditionalPowers.WindowCell
open TubeGridLabels AffineTubeGrid
def Plane (b d : ℕ) := {A : AffineSubspace ℝ (E b) // (A : Set (E b)).Nonempty ∧ Module.finrank ℝ A.direction = d}

def cell {b : ℕ} (r : ℝ) (k : Fin b → ℤ) : Set (E b) := tag r ⁻¹' {k}

theorem measurable_cell {b : ℕ} (r : ℝ) (k : Fin b → ℤ) : MeasurableSet (cell r k) :=
  (measurable_tag r) (measurableSet_singleton _)

def gridFactor (b d : ℕ) : ℝ := 7^b * (9+4*((b:ℝ)+1))^d

theorem gridFactor_nonneg (b d : ℕ) : 0 ≤ gridFactor b d := by unfold gridFactor; positivity

/-- One step on an arbitrary measurable subset of one cell. Original input mass is
not required to be atomic or positive. Fine labels need not refine the coarse grid. -/
theorem extract_cell {b d : ℕ} (μ : Measure (E b)) [IsFiniteMeasure μ]
    (M α : ℝ) (hM : 1 ≤ M) (k : Fin b → ℤ) (S : Set (E b))
    (hS : MeasurableSet S) (hSk : S ⊆ cell M⁻¹ k) :
    ∃ (G : Set (E b)) (F : Finset (Fin b → ℤ)), MeasurableSet G ∧ G ⊆ S ∧
      (∀ A : Plane b d, μ.real (G ∩ tube A.1 (M^2)⁻¹) ≤ M^(-α) * μ.real S) ∧
      (∀ x ∈ S, x ∉ G → tag (M^2)⁻¹ x ∈ F) ∧
      (F.card : ℝ) ≤ gridFactor b d * M^((d:ℝ)+α) := by
  classical
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hε : 0 < M^(-α) := Real.rpow_pos_of_pos hM' _
  let r : ℝ≥0 := ⟨(M^2)⁻¹, by positivity⟩
  have hr : 0 < r := by change 0 < (M^2)⁻¹; positivity
  let T := fun A : Plane b d => tube A.1 (r:ℝ)
  obtain ⟨G,Q,hG,hGS,hcap,hcov,hQ⟩ := MeasureTubeExtraction.relative_cell μ T
    (fun A => measurable_tube _ _) S hS hε
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let R := ((b:ℝ)+1)*M⁻¹
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hball : S ⊆ closedBall z R := by
      intro x hx
      exact mem_closedBall.mpr (cell_diameter _ (inv_pos.mpr hM') _ _ ((hSk hx).trans (hSk hz).symm))
    choose K hK hnK using fun A : Plane b d => tube_cells A.1 A.2.1 z R hR r hr
    refine ⟨G,Q.biUnion K,hG,hGS,hcap,?_,?_⟩
    · intro x hx hg
      obtain ⟨A,hA,hxA⟩ := hcov x hx hg
      exact Finset.mem_biUnion.mpr ⟨A,hA,hK A x ⟨hball hx,hxA⟩⟩
    · have hratio : 1+2*(2*R+4*(r:ℝ))/r ≤ (9+4*((b:ℝ)+1))*M := by
        change 1 + 2*(2*(((b:ℝ)+1)*M⁻¹)+4*(M^2)⁻¹)/(M^2)⁻¹ ≤ _
        field_simp
        nlinarith
      have hp (A : Plane b d) : ((K A).card:ℝ) ≤ gridFactor b d * M^d := by
        have Ha := hnK A
        rw [A.2.2] at Ha
        calc
          _ ≤ _ := Ha
          _ ≤ 7^b * ((9+4*((b:ℝ)+1))*M)^d := by
            gcongr
          _ = _ := by unfold gridFactor; rw [mul_pow]; ring
      have hQN : (Q.card:ℝ) ≤ M^α := by
        simpa only [Real.rpow_neg hM'.le, inv_inv] using hQ
      have hz' : ((Q.biUnion K).card:ℝ) ≤ ∑ a ∈ Q, ((K a).card:ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s:=Q) (t:=K)
      calc
        _ ≤ _ := hz'
        _ ≤ ∑ _a ∈ Q, (gridFactor b d * M^d) := Finset.sum_le_sum fun a _ => hp a
        _ = (Q.card:ℝ) * (gridFactor b d*M^d) := by simp
        _ ≤ (M^α) * (gridFactor b d*M^d) := mul_le_mul_of_nonneg_right hQN (mul_nonneg (gridFactor_nonneg b d) (pow_nonneg hM'.le _))
        _ = _ := by rw [Real.rpow_add hM', Real.rpow_natCast]; ring
  · refine ⟨G,∅,hG,hGS,hcap,?_,?_⟩
    · intro x hx; exact (hn ⟨x,hx⟩).elim
    · simp only [Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (gridFactor_nonneg _ _) (Real.rpow_nonneg hM'.le _)
end ConditionalPowers.WindowCell

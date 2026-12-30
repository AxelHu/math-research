module

public import PriceGrid.Thresholds

/-!
# Directional cut integrals of signed outputs

For every fixed system of scalar coordinates, the integral over the real
threshold equals the number of internal copies times the corresponding
integral for the original code. This is before any angular averaging.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real MeasureTheory

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (n : ℕ) (w : I → ℝ) (σ : Labels F C n) (K : Type) [Field K]

def outputProfile (t : ℝ) :=
  Real.log (flattening (lattice _ n) (above F n w t) (output F C n σ K)).rank

theorem outputProfile_eq :
    outputProfile F C n w σ K =
      fun t => ∑ o : Box (Fine F) n, profile C w (t - level n (lifted F w) o) := by
  funext t
  rw [outputProfile, grid_rank, Nat.cast_prod, log_prod]
  · apply Finset.sum_congr rfl
    intro o _
    rw [original_log_rank]
    unfold profile translatedCut
    congr 1
    funext i
    exact propext sub_lt_iff_lt_add'.symm
  exact fun _ _ => Nat.cast_ne_zero.mpr (original_rank_pos _ _ _).ne'

theorem outputProfile_integrable : Integrable (outputProfile F C n w σ K) := by
  rw [outputProfile_eq]
  exact integrable_finsetSum _ fun _ _ => (profile_integrable C w).comp_sub_right _

theorem integral_outputProfile :
    (∫ t, outputProfile F C n w σ K t) =
    (n : ℝ) ^ Fintype.card (Fine F) * (directionMoment C w + directionMoment C (-w)) := by
  rw [outputProfile_eq, integral_finsetSum _
    (fun _ _ => (profile_integrable C w).comp_sub_right _)]
  simp only [integral_sub_right_eq_self,integral_profile, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul, Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem directional_identity :
    (∫ t, outputProfile F C n w σ K t) = (n : ℝ) ^ Fintype.card (Fine F) *
      ∫ t, Real.log (original C (fun i => t < w i) K).rank := by
  simp only [integral_outputProfile,original_log_rank]
  rw [← integral_profile C w]
  rfl

end PhasePrices.Grid

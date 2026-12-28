import PrimitiveInverse
import PolynomialSpectrum

/-! The inclusion of multilinear law compacta preserves every whole block.
Mixed convolutions give test statistics of the same terminal rank. -/
noncomputable section
namespace LawComparison
open BiasSpectrum PolynomialSpectrum Set
open scoped BigOperators Classical Ordinal

variable {A : Type} [AddCommGroup A] [Fintype A] {d a b : ℕ}

theorem finite_model : laws (Fin (d+2)) A ⊆ exactLaws (d+2) A := by
  rw [←attained]
  simpa only [Fintype.card_fin] using (include_laws (κ:=Fin (d+2)) (A:=A))

theorem whole_blocks (d j : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    laws (Fin (d+2)) A ∩ stage (exactLaws (d+2) A) (ω^(d:Rank)*j) =
      stage (laws (Fin (d+2)) A) (ω^(d:Rank)*j) := by
  apply Subset.antisymm
  · rw [←attained, PrimitiveInverse.stabilizers (Fintype.card_fin _) j]
    exact fun _ h => ⟨h.1, stabilizer_upper h.2⟩
  · exact fun _ h => ⟨stage_subset _ _ h, stage_mono finite_model _ h⟩

def mixed (a b : ℕ) (μ : Law A) : ℝ :=
  (𝔼 χ, μ χ ^ a * starRingEnd ℂ (μ χ) ^ b).re

lemma mixed_cont (a b : ℕ) : Continuous (mixed (A:=A) a b) := by
  unfold mixed
  simp only [Fintype.expect_eq_sum_div_card]
  refine Complex.continuous_re.comp (Continuous.div_const (continuous_finset_sum _ ?_) _)
  intro χ _
  exact ((continuous_apply χ).pow _).mul (continuous_star.comp (continuous_apply χ) |>.pow _)

lemma mixed_eq {μ : Law A} (h : ∀ χ, μ χ = (‖μ χ‖ : ℂ)) :
    mixed a b μ = moment (a+b) μ := by
  have hn : ∀ χ, μ χ ^ a * starRingEnd ℂ (μ χ) ^ b = ((‖μ χ‖ ^ (a+b) : ℝ) : ℂ) := by
    intro χ
    conv => lhs; rw [h χ]
    simp [pow_add]
  simp only [mixed,hn,moment,Fintype.expect_eq_sum_div_card]
  simp [-Complex.ofReal_pow]

theorem mixed_last (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] (hp : 0 < a+b) :
    stage (mixed a b '' exactLaws (d+2) A) (ω^(d:Rank)*(primeLength (Nat.card A):Rank)) =
      {(Fintype.card A:ℝ)⁻¹} := by
  rw [←attained]
  have hc := mixed_cont (A:=A) a b
  refine Subset.antisymm ((compact_stage_image (cloud_compact _ _) hc _).trans ?_) ?_
  · rw [cloud_last,image_singleton]
    apply singleton_subset_iff.mpr
    change mixed a b (independent (U:=A)) = _
    rw [mixed_eq, moment_independent hp]
    intro χ
    by_cases h : χ = 0 <;> simp [independent_apply,h]
  · have h := PrimitiveInverse.last_moment (κ:=Fin (d+2)) (A:=A) (Fintype.card_fin _) hp
    rw [←h]
    refine stage_mono (closure_minimal ?_ ((cloud_compact _ _).image hc).isClosed) _
    rintro _ ⟨_,⟨X,P,hP,rfl⟩,rfl⟩
    have he := multilinear hP
    rw [Fintype.card_fin] at he
    exact ⟨law P,mem_cloud he,mixed_eq (mean_eq_bias (input_switch 0) (hP 0))⟩

end LawComparison

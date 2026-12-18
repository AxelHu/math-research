import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-! Trimming and replacing both stochastic end pieces of a phase block
costs only their approximation errors. The rank-one main term is
identified by evaluating on the constant vector. -/
noncomputable section
namespace PeakFlat.BlockSandwichRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem sandwich_replace (P₁ P₂ B proj : E→L[ℂ] E) (ε : ℝ)
    (hP₂ : ‖P₂‖≤1) (hB : ‖B‖≤1) (hproj : ‖proj‖≤1)
    (h₁ : ‖P₁-proj‖≤ε) (h₂ : ‖P₂-proj‖≤ε) :
    ‖P₁.comp (B.comp P₂)-proj.comp (B.comp proj)‖≤2*ε := by
  have hA : ‖(P₁-proj).comp (B.comp P₂)‖≤ε := by
    have hBP : ‖B.comp P₂‖≤1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hP₂).trans hB)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hBP).trans h₁)
  have hC : ‖proj.comp (B.comp (P₂-proj))‖≤ε := by
    have hb : ‖B.comp (P₂-proj)‖≤ε :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hB).trans h₂)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hproj).trans hb)
  have e : P₁.comp (B.comp P₂)-proj.comp (B.comp proj)
      = (P₁-proj).comp (B.comp P₂)+proj.comp (B.comp (P₂-proj)) := by
    ext x
    simp
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add hA hC).trans (by linarith))

theorem projection_sandwich_scalar (proj B : E→L[ℂ] E) (v : E) (ℓ : E→L[ℂ] ℂ)
    (hproj : ∀ x,proj x=(ℓ x) • v) :
    proj.comp (B.comp proj)=(ℓ (B v)) • proj := by
  ext x
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,hproj,map_smul,
    smul_eq_mul,smul_smul,mul_comm]

theorem scalar_from_one_probe (A proj : E→L[ℂ] E) (v : E) (ℓ : E→L[ℂ] ℂ)
    (c θ : ℂ) (ε δ : ℝ)
    (hproj : ℓ (proj v)=1) (hv : ‖v‖≤1) (hℓ : ‖ℓ‖≤1) (hprojnorm : ‖proj‖≤1)
    (hA : ‖A-c • proj‖≤ε) (hProbe : ‖ℓ (A v)-θ‖≤δ) :
    ‖A-θ • proj‖≤2*ε+δ := by
  have H : ‖ℓ (A v)-c‖≤ε := by
    have hE : ℓ (A v)-c=ℓ ((A-c • proj) v) := by
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,
        map_smul,hproj,smul_eq_mul,mul_one]
    rw [hE]
    exact (ℓ.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hℓ).trans <|
        ((A-c • proj).le_opNorm _).trans <| (mul_le_of_le_one_right (norm_nonneg _) hv).trans hA
  have hc : ‖c-θ‖≤ε+δ := by
    have H₀ : ‖c-ℓ (A v)‖≤ε := by rwa [norm_sub_rev]
    have H₁ := norm_add_le (c-ℓ (A v)) (ℓ (A v)-θ)
    rw [sub_add_sub_cancel] at H₁
    exact H₁.trans (add_le_add H₀ hProbe)
  have hD : ‖(c-θ) • proj‖≤ε+δ := by
    exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hprojnorm).trans hc)
  have eq : A-θ • proj=(A-c • proj)+(c-θ) • proj := by rw [sub_smul]; abel
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add hA hD).trans (by linarith))

#print axioms sandwich_replace
#print axioms projection_sandwich_scalar
#print axioms scalar_from_one_probe
end PeakFlat.BlockSandwichRank

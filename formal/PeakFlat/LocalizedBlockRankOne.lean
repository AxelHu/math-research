import PeakFlat.BlockSandwichRank

/-! A trimmed phase block is close to the rank-one peak operator
when the unweighted end pieces mix and one normalized probe has
the correct peak height. -/
noncomputable section
namespace PeakFlat.LocalizedBlockRankOne
open PeakFlat.BlockSandwichRank
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem localized_block_near_rank_one
    (B P₁ P₂ K proj : X→L[ℂ] X) (v : X) (π eval : X→L[ℂ] ℂ)
    (θ : ℂ) (e₀ e₁ e₂ : ℝ)
    (hP₂ : ‖P₂‖≤1) (hK : ‖K‖≤1) (hProj : ‖proj‖≤1)
    (hv : ‖v‖≤1) (heval : ‖eval‖≤1) (hv₁ : eval (proj v)=1)
    (hProjection : ∀ x,proj x=(π x) • v)
    (hTrim : ‖B-P₁.comp (K.comp P₂)‖≤e₀)
    (hPad₁ : ‖P₁-proj‖≤e₁) (hPad₂ : ‖P₂-proj‖≤e₁)
    (hPeak : ‖eval (B v)-θ‖≤e₂) :
    ‖B-θ • proj‖≤2*(e₀+2*e₁)+e₂ := by
  let c := π (K v)
  have hS : ‖P₁.comp (K.comp P₂)-c • proj‖≤2*e₁ := by
    rw [←projection_sandwich_scalar proj K v π hProjection]
    exact sandwich_replace P₁ P₂ K proj e₁ hP₂ hK hProj hPad₁ hPad₂
  have hB : ‖B-c • proj‖≤e₀+2*e₁ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (P₁.comp (K.comp P₂)) _).trans
      (add_le_add hTrim hS)
  exact scalar_from_one_probe B proj v eval c θ _ _ hv₁ hv heval hProj hB hPeak

#print axioms localized_block_near_rank_one
end PeakFlat.LocalizedBlockRankOne

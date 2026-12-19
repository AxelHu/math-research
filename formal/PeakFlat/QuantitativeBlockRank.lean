import PeakFlat.QuantitativeBlockProbe
import PeakFlat.LocalizedBlockRankOne

/-! The central block rank-one approximation preserves the
geometric rates of padding, phase truncation, and the true probe.
Keeping this rate is necessary when the convolution order grows. -/
noncomputable section
namespace PeakFlat.QuantitativeBlockRank
open Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.CentralTransferSandwich
  PeakFlat.QuantitativeBlockProbe PeakFlat.LocalizedBlockRankOne
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem constant_products_start (P : X→L[ℂ] X) (t r : ℕ) :
    products (fun _=>P) t r=products (fun _=>P) 0 r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
      simp only [products]
      rw [ih (t+1),ih (0+1)]

theorem central_blocks_geometric_rank_one (A : ℤ→X→L[ℂ] X) (P proj : X→L[ℂ] X)
    (v : X) (π eval : X→L[ℂ] ℂ) (Z : ℕ→X) (θ : ℂ)
    (hA : ∀ j,‖A j‖≤1) (hP : ‖P‖≤1) (hProj : ‖proj‖≤1)
    (hv : ‖v‖≤1) (hPv : P v=v) (hev : ‖eval‖≤1) (hv₁ : eval (proj v)=1)
    (hProjDef : ∀ x,proj x=(π x) • v)
    {C q M σ K τ : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hD : ∀ j,‖A j-P‖≤C*q^j.natAbs)
    (D : ℕ) (_hD₀ : 0<D) (hM : 0≤M) (hσ : 0≤σ) (hσ₁ : σ<1)
    (hMix : ∀ n,‖products (fun _=>P) 0 n-proj‖≤M*σ^(n/D))
    (hK : 0≤K) (hτ : 0≤τ) (hτ₁ : τ<1)
    (hLim : ∀ m,Tendsto (fun N=>products (raw A m) 0 N v) atTop (𝓝 (Z m)))
    (hHeight : ∀ n : ℕ,‖eval (Z (2*n+1))-θ‖≤K*τ^((2*n+1)/D)) :
    ∃ C'>0,∃ γ∈Set.Ioo (0:ℝ) 1,∀ r : ℕ,
      ‖products (raw A (2*r+1)) 0 (4*r+3)-θ • proj‖≤C'*γ^(r/D) := by
  let γ := max q (max σ τ)
  have hγ₀ : 0<γ := hq.trans_le (le_max_left _ _)
  have hγ₁ : γ<1 := max_lt hq₁ (max_lt hσ₁ hτ₁)
  have hqγ : q≤γ := le_max_left _ _
  have hσγ : σ≤γ := (le_max_left _ _).trans (le_max_right _ _)
  have hτγ : τ≤γ := (le_max_right _ _).trans (le_max_right _ _)
  let T := C/(1-q)
  have hT : 0≤T := div_nonneg hC (sub_nonneg.mpr hq₁.le)
  refine ⟨5*T+4*M+K+1,by positivity,γ,⟨hγ₀,hγ₁⟩,?_⟩
  intro r
  have hExponent : r/D≤r+1 := (Nat.div_le_self r D).trans (Nat.le_succ r)
  have hPwr : q^(r+1)≤γ^(r/D) :=
    (pow_le_pow_of_le_one hq.le hq₁.le hExponent).trans (pow_le_pow_left₀ hq.le hqγ _)
  have hMixPwr : σ^((r+1)/D)≤γ^(r/D) :=
    (pow_le_pow_of_le_one hσ hσ₁.le (Nat.div_le_div_right (Nat.le_succ r))).trans
      (pow_le_pow_left₀ hσ hσγ _)
  have hPeakPwr : τ^((2*r+1)/D)≤γ^(r/D) :=
    (pow_le_pow_of_le_one hτ hτ₁.le (Nat.div_le_div_right (by omega))).trans
      (pow_le_pow_left₀ hτ hτγ _)
  let B := products (raw A (2*r+1)) 0 (4*r+3)
  let P₁ := products (fun _=>P) 0 (r+1)
  let P₂ := products (fun _=>P) (3*r+2) (r+1)
  let K' := products (clipped A P r) (r+1) (2*r+1)
  have hK' : ‖K'‖≤1 := products_norm_le_one _ (fun n=>by unfold clipped; split <;> simp [*,raw]) _ _
  have hP₂ : ‖P₂‖≤1 := products_norm_le_one _ (fun _=>hP) _ _
  have h₁ : ‖P₁-proj‖≤M*γ^(r/D) := (hMix _).trans (mul_le_mul_of_nonneg_left hMixPwr hM)
  have h₂ : ‖P₂-proj‖≤M*γ^(r/D) := by
    dsimp only [P₂]
    rw [constant_products_start P (3*r+2) (r+1)]
    exact h₁
  have hA0 := trim_local_center_block A P hA hP C q hC hq.le hq₁ hD r
  rw [clip_sandwich_exact] at hA0
  have hTrim : ‖B-P₁.comp (K'.comp P₂)‖≤(2*T)*γ^(r/D) := by
    refine hA0.trans ?_
    unfold T
    have H := mul_le_mul_of_nonneg_left hPwr (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hC) (sub_nonneg.mpr hq₁.le))
    nlinarith only [H,show C*(2*(q^(r+1)/(1-q)))=(2*C/(1-q))*q^(r+1) by ring,
      show 2*(C/(1-q))*γ^(r/D)=(2*C/(1-q))*γ^(r/D) by ring]
  have hProb : ‖eval (B v)-θ‖≤(T+K)*γ^(r/D) := by
    have hE := central_block_true_probe_error A P v eval Z hA hP hv hPv hev C q hC hq hq₁ hD hLim r
    rw [norm_sub_rev] at hE
    have H := (norm_sub_le_norm_sub_add_norm_sub _ (eval (Z (2*r+1))) _).trans
      (add_le_add hE (hHeight _))
    have h₃ := mul_le_mul_of_nonneg_left hPwr hT
    have h₄ := mul_le_mul_of_nonneg_left hPeakPwr hK
    change ‖eval (B v)-θ‖≤_ at H
    refine H.trans ?_
    nlinarith only [h₃,h₄,show C*q^(r+1)/(1-q)=T*q^(r+1) by unfold T; ring]
  have H := localized_block_near_rank_one B P₁ P₂ K' proj v π eval θ _ _ _
    hP₂ hK' hProj hv hev hv₁ hProjDef hTrim h₁ h₂ hProb
  exact H.trans (by nlinarith only [pow_nonneg hγ₀.le (r/D)])

#print axioms central_blocks_geometric_rank_one
end PeakFlat.QuantitativeBlockRank

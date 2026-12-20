import DependentRotations.WeakAccuracy

/-!
# Uniform accuracy for all realized families

A single law on the words works for every represented family at the
given growth scale. The number of cuts is fixed before the word length.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter MeasureTheory

variable {α G E ι : Type*} [Fintype α] [Fintype ι]
  [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {R : G → E ≃ₗᵢ[ℝ] E} {d : G → G → ℝ}
  {T : List α → E ≃ₗᵢ[ℝ] E} {J : E →L[ℝ] Lp ℝ 2 μ}
  {chart : G → ι → ℝ} {p : List α → ℝ} {C B K γ A P D : ℝ} {b : ℕ}

/-- Short approximations at every prescribed accuracy. -/
def PolylogNets (T : List α → E ≃ₗᵢ[ℝ] E) (R : G → E ≃ₗᵢ[ℝ] E)
    (d : G → G → ℝ) (b : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ a K : ℝ, ∀ᶠ m : ℕ in atTop, ∃ M : ℕ,
    (M:ℝ) ≤ K * Real.log m ^ a ∧
      RatioNet (blockOp T b 1) (orbitAction R) d M ((m:ℝ)^(-B))

theorem WordSource.uniform (h : WordSource p C) (hf : ∀ w, 0 < p w)
    (hb : 0 < b) (hT : OutsideFirst T)
    (hR : ∀ w, Normalizes μ R d (T w).symm)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y, sourceCost T p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (hn : PolylogNets T R d b)
    (hchart : BoxChart d chart B) (hd : ∀ g h, d g (g*h) = d 1 h)
    (hm : ∀ r, MeasurableSet (closedBall d 1 r))
    (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hK : 0 ≤ K) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ f : (Fin m → α) → G → ℝ, Realized R d (wordOp T m) J f (K*(m:ℝ)^P) →
        |∑ i, cutLaw p b k m i * (f i 1 - ∫ g, f i g ∂μ)| ≤ (m:ℝ)^(-A) := by

  obtain ⟨k, hk, hkD⟩ := enough_repeats (netPower A P (Fintype.card ι)) hγ
  obtain ⟨a, H, hnet⟩ := hn _ (netPower_pos hA hP (Fintype.card ι))
  have hv := h.mixing hf hb hk hT hR hγ hD hdrop a H _ hnet
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨k,hk,?_⟩
  filter_upwards [hv, ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop (K*(1+3*coverFactor B (Fintype.card ι))))]
    with m hmix hm' hbig
  exact ⟨hmix.1, hmix.2.1, hchart.accuracy hd (hm _) hJ hA hP hK hm' hbig hkD hmix.1 hmix.2.2⟩

end DependentRotations.Mixing

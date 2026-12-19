import ResonantClocks.AnalyticSublevel

/-! Nullity of analytic zero loci on the entire open domain for the
actual product law, including overlapping systems. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open Metric

theorem compact_zero_set (hf : ∀ i, (D i).Full) {Ω K : Set (∀ i, E i)}
    (hΩ : IsPreconnected Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    {g : (∀ i, E i) → ℝ} (hg : AnalyticOnNhd ℝ g Ω) (hnz : ∃ x ∈ Ω, g x ≠ 0) :
    law D {x ∈ K | g x = 0} = 0 := by
  let F := LinearMap.toSpanSingleton ℝ _ g
  have hA : ∀ p : ℝ, AnalyticOnNhd ℝ (F p) Ω :=
    fun p => (analyticOnNhd_const (v := p)).smul hg
  have he (p : ℝ) (hp : p ∈ ({1} : Set ℝ)) : ∃ x ∈ Ω, evaluation F x p ≠ 0 := by
    obtain ⟨x,hx,h⟩ := hnz
    obtain rfl : p = 1 := hp
    exact ⟨x,hx,by simpa [evaluation_apply,F] using h⟩
  obtain ⟨c,hc,h⟩ := compact_exponential D hf hΩ (evaluation_analytic hA) hK hk
    isCompact_singleton he
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (decay hc)
  filter_upwards [h] with t ht
  apply le_trans _ (ht 1 rfl (by simp))
  refine measureReal_mono ?_
  rintro x ⟨hx,hh⟩
  exact ⟨hx,by simp [evaluation_apply,F,hh,(exp_pos _).le]⟩

theorem ae_nonzero (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω)
    {g : (∀ i, E i) → ℝ} (hg : AnalyticOnNhd ℝ g Ω) (hnz : ∃ x ∈ Ω, g x ≠ 0) :
    ∀ᵐ x ∂law D, x ∈ Ω → g x ≠ 0 := by
  letI : LocallyCompactSpace Ω := ho.locallyCompactSpace
  obtain ⟨K,hK,hU⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := Ω)).mpr inferInstance
  have hs (n : ℕ) : K n ⊆ Ω := (Set.subset_iUnion K n).trans hU.subset
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null fun n =>
    compact_zero_set D hf hΩ (hK n) (hs n) hg hnz)
  intro x hx
  change ¬(x ∈ Ω → g x ≠ 0) at hx
  push Not at hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hU.symm.subset hx.1)
  exact Set.mem_iUnion.mpr ⟨n,hn,hx.2⟩

end ResonantClocks.Sublevel

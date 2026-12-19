import PeakFlat.Bridge.ActualClock

/-! A common reducing subspace for *all* limiting directions.
Include every finite limit of small scalar multiples of extremizing
sequences. This convention is invariant under positive words and is
unchanged by normalization away from zero. -/

noncomputable section
namespace PeakLink
open Filter Topology PeakBridge

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (T : PeakSystem I V)

def limits : Set V := {v | ∃ (x : ℕ → V) (s : ℕ → ℝ), T.Extremal x ∧
  Tendsto s atTop (𝓝 0) ∧ Tendsto (fun j => s j • x j) atTop (𝓝 v)}

def peakSpace : Submodule ℝ V := Submodule.span ℝ (limits T)

theorem limits_smul {v : V} (hv : v ∈ limits T) (b : ℝ) : b • v ∈ limits T := by
  obtain ⟨x,s,hx,hs,hl⟩ := hv
  refine ⟨x,fun j => b*s j,hx,by simpa using hs.const_mul b,?_⟩
  simpa only [mul_smul] using hl.const_smul b

theorem limits_positive {v : V} (hv : v ∈ limits T) {g : V →L[ℝ] V} (hg : g ∈ T.positive) :
    g v ∈ limits T := by
  obtain ⟨x,s,hx,hs,hl⟩ := hv
  refine ⟨_,s,T.positive_extremal hg hx,hs,?_⟩
  simpa only [Function.comp_def,map_smul] using (g.continuous.tendsto v).comp hl

theorem preserved (i : I) {x : V} (hx : x ∈ peakSpace T) : T.L i x ∈ peakSpace T := by
  have h : (peakSpace T).map (T.L i).toLinearMap ≤ peakSpace T := by
    unfold peakSpace
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨z,hz,rfl⟩
    exact limits_positive T hz (show T.L i ∈ T.positive from Submonoid.subset_closure ⟨i,rfl⟩)
  exact h ⟨x,hx,rfl⟩

theorem limits_separated : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ limits T, T.Separated u B := by
  obtain ⟨B,η,hB,hη,H⟩ := T.relative_exclusion
  refine ⟨B,hB,?_⟩
  rintro u ⟨x,s,hx,hs,hu⟩ g hg h hh hne
  have he (L : V →L[ℝ] V) : Tendsto (fun n => s n • L (x n)) atTop (𝓝 (L u)) := by
    simpa only [Function.comp_def,map_smul] using (L.continuous.tendsto u).comp hu
  exact T.extremal_relative hη H (T.positive_extremal hg hx) (T.positive_extremal hh hx) hne
    hs (he g) (he h)

variable [FiniteDimensional ℝ V]

theorem unit_limit {x : ℕ → V} (h : T.Extremal x) :
    ∃ u ∈ limits T, ‖u‖=1 := by
  obtain ⟨u,f,hu,hf,hlim⟩ := normalized_subsequence x h.1
  have he : T.Extremal (x ∘ f) := ⟨h.1.comp hf.tendsto_atTop,h.2.comp hf.tendsto_atTop⟩
  exact ⟨u,⟨_,_,he,tendsto_inv_atTop_zero.comp he.1,hlim⟩,hu⟩

theorem transverse_vanish {x : ℕ → V} (h : T.Extremal x) :
    Tendsto (fun n => ‖x n-(peakSpace T).starProjection (x n)‖/‖x n‖) atTop (𝓝 0) := by
  let W := peakSpace T
  let e (n : ℕ) := ‖x n-W.starProjection (x n)‖/‖x n‖
  change Tendsto e atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hf' : T.Extremal (x ∘ f) := ⟨h.1.comp hf,h.2.comp hf⟩
  obtain ⟨u,g,_,hg,hlim⟩ := normalized_subsequence (x ∘ f) hf'.1
  have he : T.Extremal ((x ∘ f) ∘ g) := ⟨hf'.1.comp hg.tendsto_atTop,hf'.2.comp hg.tendsto_atTop⟩
  have hmem : u ∈ limits T := ⟨_,_,he,tendsto_inv_atTop_zero.comp he.1,hlim⟩
  exact ⟨g,transverse_error W (Submodule.subset_span hmem) hlim⟩

end PeakLink

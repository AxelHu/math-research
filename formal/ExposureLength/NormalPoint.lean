import ExposureLength.TangentDual

/-! A finite sum of zeros gives a genuine nonzero base point
realizing the whole normal cone. -/

noncomputable section
namespace TangentChains.Length

open Reduction ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem nonzero_of_dimension (hd : 0 < Module.finrank ℝ (Submodule.span ℝ (zeros K R))) :
    ∃ x ∈ zeros K R, x ≠ 0 := by
  by_contra! hn
  have ht : Submodule.span ℝ (zeros K R) = ⊥ :=
    le_bot_iff.mp (Submodule.span_le.mpr fun x hx => by rw [hn _ hx]; exact Submodule.zero_mem _)
  rw [ht] at hd
  exact (show Module.finrank ℝ (⊥ : Submodule ℝ E) = 0 by simp).not_gt hd

theorem normal_point (hc : ConeHyp K) (hm : MaximumOn K F R) (hr : ∀ p ∈ K, 0 ≤ R p)
    (hd : 0 < Module.finrank ℝ (Submodule.span ℝ (zeros K R))) :
    ∃ p ∈ zeros K R, p ≠ 0 ∧ DualPos (tangent K p) = DualFace K R := by
  obtain ⟨x,hx,hne⟩ := nonzero_of_dimension hd
  obtain ⟨U,hu,hs⟩ := spanning_tests (zeros K R)
  let v := ∑ z ∈ U, z
  let p := x + v
  have hv : v ∈ K := sum_mem hc U fun _ hy => (hu hy).1
  have hp : p ∈ K := hc.add hx.1 hv
  have hp' : p ≠ 0 := by
    intro h0
    have hl : v = -x := (neg_eq_of_add_eq_zero_right h0).symm
    exact hne (hc.pointed hx.1 (hl ▸ hv))
  have he (i : ι) (z) (hz : z ∈ zeros K R) : F i z ≤ 0 :=
    ((hm z hz.1).1 i).trans_eq hz.2
  have hR : R p = 0 := by
    obtain ⟨i,hi⟩ := (hm _ hp).2
    refine le_antisymm ?_ (hr _ hp)
    rw [← hi]
    unfold p v
    rw [map_add,map_sum]
    exact add_nonpos (he i x hx) (Finset.sum_nonpos fun z hz => he i z (hu hz))
  refine ⟨p,⟨hp,hR⟩,hp',?_⟩
  ext f
  rw [tangent_dual hc]
  refine ⟨?_,fun hf => ⟨fun _ hz => (hf _ hz).1,(hf _ hp).2 hR⟩⟩
  rintro ⟨hf,hf0⟩ z hz
  refine ⟨hf _ hz,fun hz' => ?_⟩
  have hsum : ∑ y ∈ U, f y = 0 := by
    have hn : f v = 0 := by
      unfold p at hf0
      rw [map_add] at hf0
      exact le_antisymm (by linarith only [hf0,hf x hx.1]) (hf _ hv)
    unfold v at hn
    rwa [map_sum] at hn
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hf _ (hu hy).1).mp hsum
  exact hs f ht z ⟨hz,hz'⟩

end TangentChains.Length

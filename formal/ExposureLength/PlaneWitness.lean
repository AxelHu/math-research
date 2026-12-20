import ExposureLength.DenseLaw

/-! A point missing outside the linear part can be tested by
the finite equations of the plane it spans with the marked point.
This argument does not require existence of a minimal face. -/

noncomputable section
namespace TangentChains.Length

open Reduction ChainOptima.Positive
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {p x k : E} {h : E →ₗ[ℝ] ℝ}

theorem finite_plane (p x : E) :
    ∃ U : Finset (E →ₗ[ℝ] ℝ), 0 ∈ U ∧ (∀ f ∈ U, f p = 0 ∧ f x = 0) ∧
      ∀ k : E, (∀ f ∈ U, f k ≤ 0) → k ∈ Submodule.span ℝ ({p,x} : Set E) := by
  let A := {f : E →ₗ[ℝ] ℝ | f p = 0 ∧ f x = 0}
  obtain ⟨V,hv,hs⟩ := spanning_tests A
  let U := insert (0 : E →ₗ[ℝ] ℝ) (V ∪ V.image Neg.neg)
  refine ⟨U,Finset.mem_insert_self _ _,?_,?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ⟨rfl,rfl⟩
    rcases Finset.mem_union.mp hf with hv'|hi
    · exact hv hv'
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨neg_eq_zero.mpr (hv hg).1,neg_eq_zero.mpr (hv hg).2⟩
  intro k hk
  have hz (f) (hf : f ∈ V) : f k = 0 := by
    have h1 := hk f (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf))
    have h2 := hk (-f) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hf)))
    exact le_antisymm h1 (neg_nonpos.mp h2)
  have hall : ∀ f ∈ A, f k = 0 := hs (LinearMap.applyₗ k) hz
  let B := Submodule.span ℝ ({p,x} : Set E)
  have hb : Region (B : Set E) :=
    ⟨B.zero_mem,fun _ _ ha hc => B.add_mem ha hc,fun t _ _ ha => B.smul_mem t ha⟩
  by_contra hn
  obtain ⟨f,hf,hf'⟩ := hb.separate B.closed_of_finiteDimensional hn
  have h0 (y : E) (hy : y ∈ B) : f y = 0 := zero_axis hf ⟨hy,B.neg_mem hy⟩
  exact hf'.ne (hall f ⟨h0 p (Submodule.subset_span (by simp)),
    h0 x (Submodule.subset_span (by simp))⟩)

omit [FiniteDimensional ℝ E] in
theorem in_plane (hc : ConeHyp K) (hk : k ∈ K) (hp : h p = 0) (hx : 0 < h x)
    (hv : 0 < h k) (he : k ∈ Submodule.span ℝ ({p,x} : Set E)) : x ∈ radial K p := by
  obtain ⟨a,b,he'⟩ := Submodule.mem_span_pair.mp he
  have hb : 0 < b := by
    rw [← he',map_add,map_smul,hp,smul_zero,zero_add,map_smul,smul_eq_mul] at hv
    exact pos_of_mul_pos_left hv hx.le
  refine ⟨b⁻¹ • k,hc.scale (inv_nonneg.mpr hb.le) hk,-(b⁻¹ * a),?_⟩
  rw [← he',smul_add,smul_smul,inv_smul_smul₀ hb.ne',neg_smul]
  abel

end TangentChains.Length

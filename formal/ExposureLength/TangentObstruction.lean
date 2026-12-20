import ExposureLength.ResidualCut
import ExposureLength.CutList
import TangentChains.Sublist

/-! A witness in the closed tangent obstructs every uniform
domination inequality on the original cone. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K : Set E} {x p : E} {m : ℕ}
    {h : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem tangent_ratio (hc : ConeHyp K) (hx : x ∈ tangent K p)
    (hh : h ∈ DualPos (tangent K p)) (hp : 0 < h x)
    (hf : ∀ i, F i p = 0) (he : ∀ i, F i x ≤ 0) (hm : MaximumOn K F R) :
    UnboundedRatio K R h := by
  intro c hc'
  by_contra! hn
  let U := {y : E | ∃ i, h y ≤ c * F i y}
  have hu : IsClosed U := by
    simp only [U,Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le h.continuous_of_finiteDimensional
        (continuous_const.mul (F i).continuous_of_finiteDimensional)
  have hs : radial K p ⊆ U := by
    rintro y ⟨k,hk,t,rfl⟩
    obtain ⟨i,hi⟩ := (hm k hk).2
    refine ⟨i,?_⟩
    rw [map_add,map_add,map_smul,map_smul,zero_axis hh (tangent_axis hc p),
      hf,smul_zero,add_zero,add_zero,hi]
    exact hn k hk
  obtain ⟨i,hi⟩ := closure_minimal hs hu hx
  exact hp.not_ge (hi.trans (mul_nonpos_of_nonneg_of_nonpos hc' (he i)))

theorem fail_from_forms [Nonempty ι] (hc : ConeHyp K) (hx : x ∈ tangent K p)
    (hh : h ∈ DualPos (tangent K p)) (hp : 0 < h x) (hf : ∀ i, F i p = 0)
    (he : ∀ i, F i x ≤ 0) (hb : ∀ k ∈ K, ∃ i, 0 ≤ F i k)
    (hcover : PositiveCover K F h) (hcard : Fintype.card ι ≤ m) :
    ¬DominationFor K (Fin m) := by
  obtain ⟨R,hm⟩ := maximum_exists K F
  have hr (k : E) (hk : k ∈ K) : 0 ≤ R k := by
    obtain ⟨i,hi⟩ := hb k hk
    exact hi.trans ((hm k hk).1 i)
  have hh' : h ∈ DualPos K := fun _ hk => hh _ (into_tangent p hk)
  have hf' : h ∈ DualFace K R :=
    fun k hk => ⟨hh' _ hk,fun hz => hcover.vanish hh' hk
      (fun i => ((hm _ hk).1 i).trans_eq hz)⟩
  exact (tangent_ratio hc hx hh hp hf he hm).not_domination hm hr hf' hcard

end TangentChains.Length

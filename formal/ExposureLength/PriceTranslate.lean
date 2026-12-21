import ExposureLength.PriceCount

/-! Translation by a common zero separates the active rows from
the cuts internal to the span. This uses no closure of a projected cone. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {R : E → ℝ} {y : E}

theorem shift [Finite ι] (hy : ∀ i, F i y ≤ 0)
    (hp : ∀ t : ℝ, 0 ≤ t → ∃ i, 0 < F i (x + t • y)) :
    ∃ i, F i y = 0 ∧ 0 < F i x := by
  obtain ⟨t,ht⟩ := (Set.finite_range (fun i => F i x / (-F i y))).bddAbove
  let r := max 0 t
  obtain ⟨i,hi⟩ := hp r (le_max_left 0 t)
  rw [map_add,map_smul,smul_eq_mul] at hi
  rcases (hy i).eq_or_lt with h0|hneg
  · exact ⟨i,h0,by simpa only [h0,mul_zero,add_zero] using hi⟩
  have hb : F i x / (-F i y) ≤ r :=
    (ht (Set.mem_range_self i)).trans (le_max_right _ _)
  have hle := (div_le_iff₀ (neg_pos.mpr hneg)).mp hb
  linarith only [hi,hle]

theorem subspace_add (hx : x ∈ U) (hy : y ∈ U) (t : ℝ) : x + t • y ∈ U :=
  U.add_mem hx (U.smul_mem t hy)

theorem live_vanish [Fintype ι] (hi : i ∈ live K F R) :
    ∀ x ∈ Submodule.span ℝ (zeros K R), F i x = 0 := by
  have hle : Submodule.span ℝ (zeros K R) ≤ (F i).ker :=
    Submodule.span_le.mpr fun x hx =>
      LinearMap.mem_ker.mpr ((Finset.mem_filter.mp hi).2 _ hx)
  exact fun _ hx => LinearMap.mem_ker.mp (hle hx)

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem live_outside (hk : ConeHyp K) (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x)
    (hx : x ∈ K) (hn : x ∉ Submodule.span ℝ (zeros K R)) :
    ∃ i ∈ live K F R, 0 < F i x := by
  obtain ⟨p,hp,ha⟩ := spanning_contact hk hm hr
  let U := Submodule.span ℝ (zeros K R)
  have hpu : p ∈ U := Submodule.subset_span hp
  have hy (i : ι) := ((hm _ hp.1).1 i).trans_eq hp.2
  have hc (t : ℝ) (ht : 0 ≤ t) : ∃ i, 0 < F i (x+t • p) := by
    have hj := hk.add hx (hk.scale ht hp.1)
    obtain ⟨i,hi⟩ := (hm _ hj).2
    refine ⟨i,?_⟩
    rw [hi]
    refine (hr _ hj).lt_of_ne fun he => hn ?_
    have hz : x + t • p ∈ U := Submodule.subset_span (show x + t • p ∈ zeros K R from
      ⟨hj,he.symm⟩)
    simpa only [add_sub_cancel_right] using U.sub_mem hz (U.smul_mem t hpu)
  obtain ⟨i,hi,hi'⟩ := shift hy hc
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha i hi⟩,hi'⟩

end TangentChains.Deletion

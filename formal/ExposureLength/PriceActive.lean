import ExposureLength.PriceCuts

/-! An exact cover outside the zero span. For the support test
we work in the joint kernel of an independent support list. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Module

variable {R : E → ℝ}

def flatSpace (K : Set E) (R : E → ℝ) :=
  Submodule.span ℝ {y | y ∈ K ∧ ∃ x ∈ K, ∃ t : ℝ, 0 < t ∧
    x + t • y ∈ Submodule.span ℝ (zeros K R)}

theorem span_le_flatSpace (hk : ConeHyp K) (R : E → ℝ) :
    Submodule.span ℝ (zeros K R) ≤ flatSpace K R := by
  apply Submodule.span_le.mpr
  intro x hx
  exact Submodule.subset_span ⟨hx.1,0,hk.zero,1,one_pos,by
    simpa only [one_smul,zero_add] using
      (show x ∈ Submodule.span ℝ (zeros K R) from Submodule.subset_span hx)⟩

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem active_count (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hD : Submodule.span ℝ (zeros K R) ≤ D)
    (hh : h ∈ DualFace K R) (hn : r ≤ 1)
    (hres : r = 1 → ∃ x ∈ D, 0 < h x ∧ ∀ i, F i x ≤ 0) :
    ∃ s : Finset ι, s ⊆ live K F R ∧
      s.card + 2 * finrank ℝ (Submodule.span ℝ (zeros K R)) + r ≤
        finrank ℝ D + finrank ℝ (flatSpace K R) ∧
      ∀ x ∈ K, x ∈ D → (∀ i ∈ s, F i x ≤ 0) → x ∈ Submodule.span ℝ (zeros K R) := by
  let U := Submodule.span ℝ (zeros K R)
  let C := K ∩ (D : Set E)
  let Q := {x ∈ C | x ∉ U}
  have hy : ∀ x ∈ Q, ∃ i ∈ live K F R, 0 < F i x :=
    fun _ hx => live_outside hk hm hr hx.1.1 hx.2
  obtain ⟨s,hs,hcov,hw⟩ := minimal_cover _ _ _ hy
  have hu (x) (hx : x ∈ C) (hx' : ∀ i ∈ s, F i x ≤ 0) : x ∈ U := by
    by_contra h
    obtain ⟨i,hi⟩ := hcov x ⟨hx,h⟩
    exact hi.not_ge (hx' _ i.property)
  refine ⟨s,hs,?_,fun _ hx hd => hu _ ⟨hx,hd⟩⟩
  have hU : U ≤ h.ker := Submodule.span_le.mpr fun x hx =>
    LinearMap.mem_ker.mpr ((hh x hx.1).2 hx.2)
  have b : Budget C s U D (flatSpace K R) F h r := by
    refine ⟨cone_ops hk D,fun _ hx => hx.2,hD,span_le_flatSpace hk R,?_,
      fun _ hx => (hh _ hx.1).1,fun _ hx => LinearMap.mem_ker.mp (hU hx),
      fun _ hi => live_vanish (hs hi),hu,?_,hn,?_⟩
    · intro x hx y hy t ht he
      exact Submodule.subset_span ⟨hy.1,x,hx.1,t,ht,he⟩
    · intro i hi
      let j : s := ⟨i,hi⟩
      obtain ⟨x,hx,hrest⟩ := hw j
      have hp := private_pos (F := fun j : s => F j) hcov hx hrest
      exact ⟨x,hx.1,hp,fun k hk hki => hrest ⟨k,hk⟩
        (fun e => hki (congrArg Subtype.val e))⟩
    intro e
    obtain ⟨x,hx,hp,hrest⟩ := hres e
    exact ⟨x,hx,hp,fun i _ => hrest i⟩
  exact b.count

end TangentChains.Deletion

import ExposureLength.PriceFace

/-! An exact sublist splits into a nonempty active cover and
an internal description by inactive rows. Any two such choices
may be combined without further compatibility conditions. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {R V : E → ℝ} [Fintype ι] [FiniteDimensional ℝ E]

theorem Exact.split (a : Exact K F R S V) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ y ∈ K, 0 ≤ R y) :
    (S ∩ live K F R).Nonempty ∧ coversOutside K F R (S ∩ live K F R) ∧
      represents K R (fun i : ↥(S \ live K F R) => F i) := by
  obtain ⟨p,hp,ha⟩ := spanning_contact hk hm hr
  obtain ⟨i,hi⟩ := (a.maximum p hp.1).2
  have he := hi.trans ((a.zero_iff _ hp.1).mpr hp.2)
  refine ⟨⟨i,Finset.mem_inter.mpr ⟨i.property,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ha _ he⟩⟩⟩,?_,?_⟩
  · intro x hx hf
    by_contra hn
    rw [← a.zero_eq] at hn
    obtain ⟨j,hj,hpos⟩ := live_outside hk a.maximum (fun _ hy => (a.bounds _ hy).1) hx hn
    have hz := (Finset.mem_filter.mp hj).2
    rw [a.zero_eq] at hz
    exact hpos.not_ge (hf _ (Finset.mem_inter.mpr
      ⟨j.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩))
  intro x hx
  refine ⟨fun hx' j => ((hm _ hx.1).1 j).trans_eq hx',?_⟩
  intro hf
  obtain ⟨j,hj⟩ := (a.maximum _ hx.1).2
  apply (a.zero_iff _ hx.1).mp
  refine le_antisymm (hj.symm.trans_le ?_) (a.bounds _ hx.1).1
  by_cases h : j.val ∈ live K F R
  · exact (live_vanish h _ hx.2).le
  exact hf ⟨j,Finset.mem_sdiff.mpr ⟨j.property,h⟩⟩

theorem exact_iff_split (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ y ∈ K, 0 ≤ R y) :
    (∃ V : E → ℝ, Exact K F R S V) ↔
      (S ∩ live K F R).Nonempty ∧ coversOutside K F R (S ∩ live K F R) ∧
      represents K R (fun i : ↥(S \ live K F R) => F i) := by
  refine ⟨fun ⟨_,a⟩ => a.split hk hm hr,?_⟩
  rintro ⟨hn,ha,hb⟩
  have he : (S ∩ live K F R) ∪ (S \ live K F R) = S := by
    ext i
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have h := join hm hn Finset.inter_subset_right ha hb
  rw [he] at h
  exact h

end TangentChains.Deletion

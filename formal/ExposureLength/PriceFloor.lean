import ExposureLength.PriceSplit

/-! All lower bounds which vanish on the zeros can be checked
on the active sublist alone. There is no restriction on the
number of lower bounds or on their signs. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {R V : E → ℝ} [Fintype ι] [FiniteDimensional ℝ E]

theorem Exact.floor_iff (a : Exact K F R S V) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ y ∈ K, 0 ≤ R y) (hh : ∀ y ∈ zeros K R, h y = 0) :
    (∀ x ∈ K, h x ≤ V x) ↔
      ∀ x ∈ K, ∃ i ∈ S ∩ live K F R, h x ≤ F i x := by
  refine ⟨?_,?_⟩
  · intro hb x hx
    obtain ⟨p,hp,ha⟩ := spanning_contact hk hm hr
    obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (F i x - h x) / (-F i p))).bddAbove
    let t := max 0 M + 1
    have hk' := hk.add hx (hk.scale (show 0 ≤ t from
      add_nonneg (le_max_left _ _) one_pos.le) hp.1)
    obtain ⟨i,hi⟩ := (a.maximum _ hk').2
    have hle := (hb _ hk').trans_eq hi.symm
    rw [map_add,map_smul,hh p hp,smul_zero,add_zero,map_add,map_smul,smul_eq_mul] at hle
    have he : F i p = 0 := by
      refine (((hm p hp.1).1 i).trans_eq hp.2).eq_of_not_lt fun hneg => ?_
      have ht : (F i x - h x) / (-F i p) < t :=
        ((hM (Set.mem_range_self i.val)).trans (le_max_right _ _)).trans_lt
          (lt_add_of_pos_right _ one_pos)
      have hr' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp ht
      linarith only [hle,hr']
    exact ⟨i,Finset.mem_inter.mpr ⟨i.property,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ha _ he⟩⟩,by simpa only [he,mul_zero,add_zero] using hle⟩
  intro hb x hx
  obtain ⟨i,hi,he⟩ := hb x hx
  exact he.trans ((a.maximum _ hx).1 ⟨i,(Finset.mem_inter.mp hi).1⟩)

end TangentChains.Deletion

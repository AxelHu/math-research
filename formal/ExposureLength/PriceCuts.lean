import ExposureLength.PriceInactive

/-! Inactive terms attain the optimal number of additional cuts
inside the zero span, even against arbitrary competing linear forms. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable [FiniteDimensional ℝ E] [Fintype ι] {R : E → ℝ} {κ : Type*}

def sectionIn (K : Set E) (R : E → ℝ) := K ∩ (Submodule.span ℝ (zeros K R) : Set E)

def represents (K : Set E) (R : E → ℝ) (L : κ → E →ₗ[ℝ] ℝ) :=
  ∀ x ∈ sectionIn K R, R x = 0 ↔ ∀ j, L j x ≤ 0

omit [FiniteDimensional ℝ E] in
theorem cone_ops (hk : ConeHyp K) (D : Submodule ℝ E) :
    PositiveOperations (K ∩ (D : Set E)) := by
  constructor
  · exact fun _ _ hx hy _ ht => ⟨hk.add hx.1 (hk.scale ht hy.1),
      subspace_add hx.2 hy.2 _⟩
  exact fun _ hx t ht => ⟨hk.scale ht.le hx.1,D.smul_mem t hx.2⟩

theorem select_cuts (hk : ConeHyp K) (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ s : Finset ι, (∀ i ∈ s, i ∉ live K F R) ∧
      represents K R (fun i : s => F i) ∧
      ∀ {κ : Type*} [Fintype κ] (L : κ → E →ₗ[ℝ] ℝ), represents K R L →
          s.card ≤ Fintype.card κ := by
  let C := sectionIn K R
  let Q := {x ∈ C | 0 < R x}
  let B := Finset.univ \ live K F R
  have hcov : ∀ x ∈ Q, ∃ i ∈ B, 0 < F i x := by
    rintro x ⟨hx,hpos⟩
    obtain ⟨i,hi⟩ := (hm _ hx.1).2
    have hp := hpos.trans_eq hi.symm
    exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hp.ne' (live_vanish h _ hx.2)⟩,hp⟩
  obtain ⟨s,hs,hy,hw⟩ := minimal_cover _ _ _ hcov
  let G (i : s) := F i
  have hb : represents K R G := by
    intro x hx
    refine ⟨fun h i => ((hm _ hx.1).1 i).trans_eq h,?_⟩
    intro h
    rcases (hr x hx.1).eq_or_lt with he|he
    · exact he.symm
    obtain ⟨i,hi⟩ := hy x ⟨hx,he⟩
    exact (hi.not_ge (h i)).elim
  have hn (i) (hi : i ∈ s) := (Finset.mem_sdiff.mp (hs hi)).2
  refine ⟨s,hn,hb,?_⟩
  intro κ _ L hL
  obtain ⟨p,hp,ha⟩ := spanning_contact hk hm hr
  have hpc : p ∈ C := ⟨hp.1,Submodule.subset_span hp⟩
  have hneg (i : s) : G i p < 0 := by
    refine (((hm p hp.1).1 i.val).trans_eq hp.2).lt_of_ne fun e => hn _ i.property ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha _ e⟩
  have he (x) (hx : x ∈ C) := (hb x hx).symm.trans (hL x hx)
  rw [← Fintype.card_coe]
  apply inactive_count (cone_ops hk _) he hpc hneg
  intro i
  obtain ⟨x,hx,hrest⟩ := hw i
  exact ⟨x,hx.1,private_pos (F := G) hy hx hrest,hrest⟩

end TangentChains.Deletion

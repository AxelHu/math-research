import ExposureLength.PriceLaw

/-! The dimension in the price bound is the dimension of
the smallest face containing the zero cone. The formula needs
neither closedness nor exposedness of that face. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Length

variable {Y : Set E}

structure Facial (K C : Set E) : Prop where
  region : Region C
  sub : C ⊆ K
  inherit_left : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ C → x ∈ C

def generatedFace (K Y : Set E) :=
  {x | x ∈ K ∧ ∃ y ∈ K, x + y ∈ Submodule.span ℝ Y}

theorem generated_facial (hk : Region K) (Y : Set E) : Facial K (generatedFace K Y) := by
  refine ⟨⟨?_,?_,?_⟩,fun _ hx => hx.1,?_⟩
  · exact ⟨hk.zero,0,hk.zero,by simp⟩
  · rintro x y ⟨hx,u,hu,he⟩ ⟨hy,v,hv,hf⟩
    refine ⟨hk.add hx hy,u+v,hk.add hu hv,?_⟩
    rw [add_add_add_comm]
    exact Submodule.add_mem _ he hf
  · rintro t x ht ⟨hx,y,hy,he⟩
    refine ⟨hk.scale ht hx,t • y,hk.scale ht hy,?_⟩
    rw [← smul_add]
    exact Submodule.smul_mem _ _ he
  rintro x hx y hy ⟨_,z,hz,he⟩
  exact ⟨hx,y+z,hk.add hy hz,by rw [← add_assoc]; exact he⟩

theorem generated_contains (hk : Region K) (hy : Y ⊆ K) : Y ⊆ generatedFace K Y :=
  fun x hx => ⟨hy hx,0,hk.zero,by rw [add_zero]; exact Submodule.subset_span hx⟩

theorem span_difference (hc : Region C) (hy : Y ⊆ C) (hx : x ∈ Submodule.span ℝ Y) :
    ∃ u ∈ C, ∃ v ∈ C, x = u - v := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x,hy hx,0,hc.zero,(sub_zero _).symm⟩
  | zero => exact ⟨0,hc.zero,0,hc.zero,(sub_zero _).symm⟩
  | add x y _ _ ix iy =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ix
    obtain ⟨u',hu',v',hv',rfl⟩ := iy
    exact ⟨u+u',hc.add hu hu',v+v',hc.add hv hv',by abel⟩
  | smul t x _ ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ih
    rcases le_total 0 t with ht|ht
    · exact ⟨t • u,hc.scale ht hu,t • v,hc.scale ht hv,smul_sub _ _ _⟩
    exact ⟨(-t) • v,hc.scale (neg_nonneg.mpr ht) hv,(-t) • u,
      hc.scale (neg_nonneg.mpr ht) hu,by rw [smul_sub,neg_smul,neg_smul]; abel⟩

theorem generated_least (hk : Region K) (hc : Facial K C) (hy : Y ⊆ C) :
    generatedFace K Y ⊆ C := by
  rintro x ⟨hx,y,hy',he⟩
  obtain ⟨u,hu,v,hv,h⟩ := span_difference hc.region hy he
  refine hc.inherit_left x hx (y+v) (hk.add hy' (hc.sub hv)) ?_
  rw [← add_assoc,h,sub_add_cancel]
  exact hu

theorem flat_eq (hk : Region K) (R : E → ℝ) :
    flatSpace K R = Submodule.span ℝ (generatedFace K (zeros K R)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨hy,x,hx,t,ht,he⟩
    refine Submodule.subset_span ⟨hy,t⁻¹ • x,hk.scale (inv_pos.mpr ht).le hx,?_⟩
    have hh := (Submodule.span ℝ (zeros K R)).smul_mem t⁻¹ he
    rw [smul_add,inv_smul_smul₀ ht.ne',add_comm] at hh
    exact hh
  apply Submodule.span_le.mpr
  rintro y ⟨hy,x,hx,he⟩
  exact Submodule.subset_span ⟨hy,x,hx,1,one_pos,by rw [one_smul,add_comm]; exact he⟩

end TangentChains.Deletion

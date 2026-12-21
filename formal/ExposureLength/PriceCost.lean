import ExposureLength.PriceFloor

/-! The exact minimum for one fixed input list is the
least active budget plus the least internal budget. The result
also allows simultaneous preservation of signed lower bounds. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {R : E → ℝ} [Fintype ι] [FiniteDimensional ℝ E]

def activePart (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (R : E → ℝ)
    (H : Set (E →ₗ[ℝ] ℝ)) (S : Finset ι) :=
  S.Nonempty ∧ S ⊆ live K F R ∧ coversOutside K F R S ∧
    ∀ h ∈ H, ∀ x ∈ K, ∃ i ∈ S, h x ≤ F i x

theorem deletion_cost_iff (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) {H : Set (E →ₗ[ℝ] ℝ)}
    (hh : ∀ h ∈ H, ∀ y ∈ zeros K R, h y = 0) (n : ℕ) :
    (∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ s.card ≤ n ∧
      ∀ h ∈ H, ∀ x ∈ K, h x ≤ V x) ↔
    (∃ (s : Finset ι) (b : ℕ) (L : Fin b → E →ₗ[ℝ] ℝ),
      activePart K F R H s ∧ represents K R L ∧ s.card + b ≤ n) := by
  constructor
  · rintro ⟨s,V,hV,hcard,hg⟩
    obtain ⟨hn,hcov,hb⟩ := hV.split hk hm hr
    let t := s \ live K F R
    let e := Fintype.equivFin t
    refine ⟨s ∩ live K F R,Fintype.card t,fun j => F (e.symm j),
      ⟨hn,Finset.inter_subset_right,hcov,?_⟩,?_,?_⟩
    · exact fun g h => (hV.floor_iff hk hm hr (hh g h)).mp (hg g h)
    · intro x hx
      rw [hb x hx]
      constructor
      · exact fun h j => h (e.symm j)
      intro h j
      simpa only [e.symm_apply_apply] using h (e j)
    rw [Fintype.card_coe]
    exact (Finset.card_inter_add_card_sdiff _ _).trans_le hcard
  rintro ⟨s,b,L,⟨hn,hs,ha,hg⟩,hL,hcard⟩
  obtain ⟨t,_,ht,hb⟩ := select_cuts hk hm hr
  obtain ⟨V,hV⟩ := join hm hn hs ha ht
  have htb := hb L hL
  rw [Fintype.card_fin] at htb
  refine ⟨s ∪ t,V,hV,((Finset.card_union_le s t).trans
    (Nat.add_le_add_left htb _)).trans hcard,?_⟩
  intro g h x hx
  obtain ⟨i,hi,hle⟩ := hg g h x hx
  exact hle.trans ((hV.maximum _ hx).1 ⟨i,Finset.mem_union_left _ hi⟩)

end TangentChains.Deletion

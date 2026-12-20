import ExposureLength.Realize

/-! A proper sublist of the original forms determines a closed
subcone. The recursion preserves the whole contact dual cone,
independently of the slopes attached to the selected forms. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E] [Fintype ι]

def sliced (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (s : Finset ι) (b : ι → ℝ) :=
  subcone K (fun i : s => F i - b i • g)

theorem original_face (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ z ∈ K, 0 ≤ R z) (a : ι → ℝ) (ha : a ∈ stdSimplex ℝ ι)
    (hg : average F a ∈ DualFace K R) (hp : ∃ z ∈ K, 0 < average F a z)
    (hh : h ∈ DualFace K R) (hb : Controls K R h) (hu : UnboundedRatio K R h) :
    ∃ s : Finset ι, s ⊆ live K F R ∧ s.card < Fintype.card ι ∧
      s.card + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      ∀ (b : ι → ℝ) (r : ℕ), s.card ≤ r →
        let C := terminal K (sliced K F (average F a) s b) (average F a) r
        zeros K R ⊆ C ∧ normals K C = DualFace K R := by
  let g := average F a
  obtain ⟨s,hs,hcard,hdim,hmiss,_⟩ := select_section hc hm hr ha hg hp hh hu
  refine ⟨s,hs,hcard,hdim,?_⟩
  intro b r hle
  let L (i : s) := F i - b i • g
  let X := subcone K L
  let C := cut K g
  have hc' : ConeHyp C := Depth.on_kernel hc g
  have hh' : h ∈ DualPos C := fun _ hz => (hh _ hz.1).1
  have he := face_of_control hh hb
  have hy : PositiveCover C L h := by
    rintro z ⟨hz,hg0⟩ hz'
    change g z = 0 at hg0
    by_contra! hn
    refine hmiss (mem_contacts hc (he.ge hg) hz hz' hg0 ?_)
    intro i
    have hi : F i z - b i • g z ≤ 0 := hn i
    change F i z - g z ≤ 0
    rw [hg0,smul_zero] at hi
    rw [hg0]
    exact hi
  have hx : Region X := subcone_region hc L
  have heq : terminal K X g r = descend X r C := (descend_eq hx (of_hyp hc') r).symm
  have hz : zeros K R ⊆ descend X r C := by
    intro z hz
    have hg0 : g z = 0 := (hg _ hz.1).2 hz.2
    have hu' : z ∈ X := by
      refine ⟨hz.1,fun i => ?_⟩
      change F i z - b i • g z ≤ 0
      rw [hg0,smul_zero,sub_zero]
      exact ((hm z hz.1).1 i).trans_eq hz.2
    exact persist (C := C) hu' ⟨hz.1,hg0⟩ r
  have h0 := cost_upper r C hc' hh' s L (X := X)
    (by simpa only [Fintype.card_coe] using hle) hy (fun _ hx' => hx'.2)
  change zeros K R ⊆ terminal K X g r ∧ normals K (terminal K X g r) = DualFace K R
  rw [heq]
  refine ⟨hz,Set.Subset.antisymm ?_ ?_⟩
  · intro f hf z hk
    exact ⟨hf.1 _ hk,fun hz' => hf.2 _ (hz ⟨hk,hz'⟩)⟩
  intro f hf
  refine ⟨fun _ hk => (hf _ hk).1,?_⟩
  intro z hm'
  have hk : z ∈ K := (descend_subset X C r hm').1
  exact (he.ge hf _ hk).2 (h0 _ hm')

end TangentChains.Difference

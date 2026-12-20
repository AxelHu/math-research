import TangentChains.Sections

/-! Choose a minimum subcover on the kernel of a given convex
combination. The cuts are differences from that one combination. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h g : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ} {a : ι → ℝ} {s : Finset ι}

def cuts (F : ι → E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) (s : Finset ι) (i : s) := F i - g

theorem misses_contacts (hy : ∀ p ∈ sectionPos K g h, ∃ i : s, 0 < F i p) :
    LinearMap.toContinuousLinearMap g ∉ contacts K h (cuts F g s) := by
  rintro ⟨_,p,hp,h1,hz,hc⟩
  change g p = 0 at hz
  obtain ⟨i,hi⟩ := hy p ⟨hp,h1.symm ▸ one_pos,hz⟩
  have he : F i p - g p ≤ 0 := hc i
  rw [hz,sub_zero] at he
  exact hi.not_ge he

theorem select_section [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (ha : a ∈ stdSimplex ℝ ι)
    (hg : average F a ∈ DualFace K R) (hp : ∃ p ∈ K, 0 < average F a p)
    (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ s : Finset ι, s ⊆ live K F R ∧ s.card < Fintype.card ι ∧
      s.card + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      LinearMap.toContinuousLinearMap (average F a) ∉ contacts K h (cuts F (average F a) s) ∧
      ∃ z : s → E, (∀ i, z i ∈ sectionPos K (average F a) h) ∧
        Columns (cuts F (average F a) s) z := by
  let g := average F a
  have hy (x) (hx : x ∈ sectionPos K g h) : ∃ i ∈ live K F R, 0 < F i x :=
    live_cover hc hm hr hh x ⟨hx.1,hx.2.1⟩
  obtain ⟨s,hs,hcov,hw⟩ := minimal_cover _ _ _ hy
  let G (i : s) := F i
  obtain ⟨z,hz,he⟩ := positive_pivots (F := G) (section_operations hc g h) hcov hw
  have hsmall := drop_index (s := s) ha (F := F) (z := z) he (fun i => (hz i).2.2)
  have h0 (p) (hp : p ∈ zeros K R) (i : s) : G i p = 0 :=
    (Finset.mem_filter.mp (hs i.property)).2 p hp
  have hle (p) (hp : p ∈ K) : g p ≤ R p := average_le ha hm hp
  have hcard := adjoin_rank (F := G) (z := z) he hz hp hh hg hu h0 hle
    (fun p hp i => (hm p hp).1 i)
  refine ⟨s,hs,hsmall,by simpa using hcard,misses_contacts hcov,z,hz,?_⟩
  intro i j
  change F j (z i) - g (z i) = _
  rw [(hz i).2.2,sub_zero]
  exact he i j

end TangentChains.Sections

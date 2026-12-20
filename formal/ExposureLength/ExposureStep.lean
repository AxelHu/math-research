import ExposureLength.Stage

/-! A strict exposing cut on a dense stage. The exposing form is
a probability average of the retained forms. On its zero face the
cover can be made proper by one more application of positive pivots. -/

noncomputable section
namespace TangentChains.Length

open Reduction Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K G : Set E} {p x : E}
    {h : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

theorem Stage.exposing (a : Stage K p x h G) (hc : ConeHyp K)
    (hd : G ⊆ closure (radial K p ∩ G)) (hy : PositiveCover (K ∩ G) F h)
    (hp : ∀ i, F i p = 0) (hx : ∀ i, F i x ≤ 0) :
    ∃ b ∈ stdSimplex ℝ ι, average F b ∈ DualPos G ∧ average F b x = 0 ∧
      ∃ z ∈ G, 0 < average F b z := by
  have hc' := a.region.restrict a.closed hc
  have hv := a.positive_point hd
  obtain ⟨w,hw,hw'⟩ := hv
  obtain ⟨i,_⟩ := hy w hw hw'
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨R,hm⟩ := maximum_exists (K ∩ G) F
  have hn : h ∈ DualPos (K ∩ G) := fun _ hk => a.nonneg _ (a.sub hk.2)
  have hr := cover_nonnegative hc' hn ⟨w,hw,hw'⟩ hy hm
  have hh : h ∈ DualFace (K ∩ G) R := fun v hk =>
    ⟨hn _ hk,fun he => hy.vanish hn hk fun j => ((hm v hk).1 j).trans_eq he⟩
  obtain ⟨b,hb,hg,z,hz,he⟩ := unit_support hc' hm hr hh ⟨w,hw,hw'⟩
  have h0 : average F b p = 0 := by simp [average_eval,hp]
  have hq : average F b ∈ DualPos G :=
    nonneg_of_dense a.region a.line hd (fun _ hk => (hg _ hk).1) h0
  refine ⟨b,hb,hq,le_antisymm ?_ (hq _ a.point),z,hz.2,one_pos.trans_eq he.symm⟩
  rw [average_eval]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hb.1 j) (hx j)

theorem Stage.advance (a : Stage K p x h G) (hc : ConeHyp K)
    (hd : G ⊆ closure (radial K p ∩ G)) (hy : PositiveCover (K ∩ G) F h)
    (hp : ∀ i, F i p = 0) (hx : ∀ i, F i x ≤ 0) :
    ∃ B, Exposes G B ∧ Stage K p x h B ∧
      ∃ s : Finset ι, s.card < Fintype.card ι ∧ PositiveCover (K ∩ B) (fun i : s => F i) h := by
  obtain ⟨b,hb,hq,h0,hpos⟩ := a.exposing hc hd hy hp hx
  let q := average F b
  have hc' := a.region.restrict a.closed hc
  have hcov (w : E) (hw : w ∈ sectionPos (K ∩ G) q h) :
      ∃ i ∈ Finset.univ, 0 < F i w := by
    obtain ⟨i,hi⟩ := hy w hw.1 hw.2.1
    exact ⟨i,Finset.mem_univ i,hi⟩
  obtain ⟨s,_,hs,hw⟩ := minimal_cover _ _ _ hcov
  obtain ⟨z,hz,he⟩ := positive_pivots (F := fun i : s => F i)
    (section_operations hc' q h) hs hw
  have hsmall := drop_index (s := s) hb (F := F) (z := z) he (fun i => (hz i).2.2)
  refine ⟨cut G q,⟨q,hq,rfl,hpos⟩,a.next hq h0,s,hsmall,?_⟩
  rintro w ⟨hk,hg,heq⟩ hw'
  exact hs w ⟨⟨hk,hg⟩,hw',heq⟩

end TangentChains.Length

import ExposureLength.DifferenceTests

/-! Each terminal face is the exact zero set of a nonnegative
maximum with at most one term for each step and the initial g.
On X this maximum is identically g. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem realize (hc : ConeHyp K) (hg : g ∈ DualPos K)
    (hx : X ⊆ K) (hr : Region X) (r : ℕ) :
    ∃ (F : Option (Fin r) → E →ₗ[ℝ] ℝ) (T : E → ℝ),
      MaximumOn K F T ∧ (∀ z ∈ K, 0 ≤ T z ∧ g z ≤ T z) ∧
      (∀ z ∈ X, g z = T z) ∧ zeros K T = terminal K X g r ∧
      DualFace K T = normals K (terminal K X g r) := by
  let C := cut K g
  have hC : Region C := cut_region (of_hyp hc) g
  have he : terminal K X g r = descend X r C := (descend_eq hr hC r).symm
  obtain ⟨L,hx',h0,hl⟩ := encode X C r
  obtain ⟨T,ht⟩ := maximum_exists K (adjoin g L)
  have hb (z : E) (hz : z ∈ K) : g z ≤ T z := (ht z hz).1 none
  have hzero : zeros K T = terminal K X g r := by
    rw [he]
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      have hg' := le_antisymm ((hb _ hz).trans_eq hz') (hg _ hz)
      exact hl _ ⟨hz,hg'⟩ fun i => ((ht _ hz).1 (some i)).trans_eq hz'
    intro hz
    have hm : z ∈ C := descend_subset X C _ hz
    obtain ⟨i,hi⟩ := (ht _ hm.1).2
    refine ⟨hm.1,?_⟩
    rw [← hi]
    cases i with
    | none => exact hm.2
    | some j => exact h0 z hz j
  refine ⟨_,T,ht,fun z hz => ⟨(hg z hz).trans (hb z hz),hb z hz⟩,?_,hzero,?_⟩
  · intro z hz
    refine le_antisymm (hb z (hx hz)) ?_
    obtain ⟨i,hi⟩ := (ht z (hx hz)).2
    rw [← hi]
    cases i with
    | none => exact le_rfl
    | some j => exact (hx' z hz j).trans (hg z (hx hz))
  rw [← hzero,normal_zeros]

theorem RatioTest.failure (hc : ConeHyp K) (hd : RatioTest K r) :
    ¬DominationFor K (Fin (r+1)) := by
  obtain ⟨g,hg,X,hx,hr,_,h,hh,hbad⟩ := hd
  obtain ⟨F,T,ht,hb,he,_,hn⟩ := realize hc hg hx hr r
  have hu : UnboundedRatio K T h := by
    intro c hc'
    obtain ⟨z,hz,_,hgt⟩ := hbad c hc'
    exact ⟨z,hx hz,(he _ hz) ▸ hgt⟩
  exact hu.not_domination ht (fun z hz => (hb z hz).1) (hn.ge hh) (by simp)

theorem ContactTest.failure (hc : ConeHyp K) (hd : ContactTest K r) :
    ¬StableFor K (Fin (r+1)) := by
  obtain ⟨g,hg,X,hx,hr,_,hbad⟩ := hd
  obtain ⟨F,T,ht,hb,he,_,hn⟩ := realize hc hg hx hr r
  have hu : ContactLimit K T g := by
    intro ε hε
    obtain ⟨q,hq,hn',z,hz,h0,hpos⟩ := hbad ε hε
    exact ⟨q,hn.ge hq,hn',z,hx hz,hpos.trans_eq (he _ hz),h0,he _ hz⟩
  have hh : g ∈ DualFace K T := fun z hz =>
    ⟨hg _ hz,fun h0 => le_antisymm ((hb _ hz).2.trans_eq h0) (hg _ hz)⟩
  have hs := hu.lower hh (T := T) (fun z hz => ⟨(hb z hz).2,le_rfl⟩) (Set.Subset.refl _)
  obtain ⟨e,hE⟩ := surjection (m := r+1) (ι := Fin r) (by simp)
  exact fun hl => hs (hl _ _ (maximum_surjection ht hE) (fun z hz => (hb z hz).1))

end TangentChains.Difference

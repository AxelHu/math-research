import ExposureLength.Successive

/-! Exact number of halfspaces, nonpositive on a fixed set X,
needed to cover all points of C with positive h. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem shrink [Fintype ι] (hc : ConeHyp C) (hh : h ∈ DualPos C)
    (hp : ∃ z ∈ C, 0 < h z) (hy : PositiveCover C F h)
    (hf : ∀ z ∈ X, ∀ i, F i z ≤ 0) :
    ∃ s : Finset ι, s.card < Fintype.card ι ∧
      PositiveCover (step X C) (fun i : s => F i) h := by
  obtain ⟨w,hw,hw'⟩ := hp
  obtain ⟨i,_⟩ := hy w hw hw'
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨T,ht⟩ := maximum_exists C F
  have hr := cover_nonnegative hc hh ⟨w,hw,hw'⟩ hy ht
  have hh' : h ∈ DualFace C T := fun z hz =>
    ⟨hh _ hz,fun he => hy.vanish hh hz fun j => ((ht z hz).1 j).trans_eq he⟩
  obtain ⟨a,ha,hg,_⟩ := unit_support hc ht hr hh' ⟨w,hw,hw'⟩
  have hm : average F a ∈ allowed X C := by
    refine ⟨fun z hz => (hg _ hz).1,?_⟩
    intro z hz
    rw [average_eval]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha.1 j) (hf z hz j)
  have hcov (z : E) (hz : z ∈ sectionPos C (average F a) h) :
      ∃ i ∈ Finset.univ, 0 < F i z := by
    obtain ⟨j,hj⟩ := hy z hz.1 hz.2.1
    exact ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨s,_,hs,hw⟩ := minimal_cover _ _ _ hcov
  obtain ⟨z,hz,he⟩ := positive_pivots (F := fun i : s => F i)
    (section_operations hc (average F a) h) hs hw
  have hb := drop_index (s := s) ha (F := F) (z := z) he (fun j => (hz j).2.2)
  exact ⟨s,hb,fun y hy hv => hs y ⟨hy.1,hv,hy.2 _ hm⟩⟩

universe u

theorem cost_upper (r : ℕ) :
    ∀ (C : Set E), ConeHyp C → h ∈ DualPos C →
      ∀ (ι : Type u) [Fintype ι] (F : ι → E →ₗ[ℝ] ℝ),
        Fintype.card ι ≤ r → PositiveCover C F h → (∀ z ∈ X, ∀ i, F i z ≤ 0) →
        ∀ z ∈ descend X r C, h z = 0 := by
  induction r with
  | zero =>
    intro C _ hh ι _ F hcard hy _ z hz
    refine le_antisymm ?_ (hh _ hz)
    by_contra! hv
    obtain ⟨i,_⟩ := hy _ hz hv
    exact (Fintype.card_pos_iff.mpr ⟨i⟩).not_ge hcard
  | succ r ih =>
    intro C hc hh ι _ F hcard hy hf z hz
    by_cases hp : ∃ w ∈ C, 0 < h w
    · obtain ⟨s,hs,hy'⟩ := shrink hc hh hp hy hf
      exact ih (step X C) (step_hyp X hc) (fun w hw => hh _ hw.1) s (fun i : s => F i)
        (by rw [Fintype.card_coe]; omega) hy' (fun w hw i => hf w hw i) z hz
    push Not at hp
    have hm := descend_subset X C (r+1) hz
    exact le_antisymm (hp z hm) (hh z hm)

theorem separation_cost (hc : ConeHyp C) (hh : h ∈ DualPos C) :
    (∀ z ∈ descend X r C, h z = 0) ↔
      ∃ F : Fin r → E →ₗ[ℝ] ℝ, (∀ z ∈ X, ∀ i, F i z ≤ 0) ∧ PositiveCover C F h := by
  constructor
  · intro hz
    obtain ⟨F,hf,_,he⟩ := encode X C r
    refine ⟨F,hf,?_⟩
    intro z hm hv
    by_contra! hn
    exact hv.ne' (hz z (he z hm hn))
  rintro ⟨F,hf,hy⟩
  exact cost_upper r C hc hh (Fin r) F (Fintype.card_fin r).le hy hf

end TangentChains.Difference

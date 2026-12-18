import MultiplicativeConvolutions.ContinuousCorrectedFekete
import Mathlib.Topology.Semicontinuity.Basic

/-! A rate with a fixed quasi-superadditive correction is the supremum
of its continuous finite-block minorants, even when true finite
entropy is only close to the smoothed finite entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyContinuousMinorants

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

def minorant (F : ℕ→X→ℝ) (K E : ℝ) (n : ℕ) (x : X) : ℝ :=
  (F n x-K-E)/(n:ℝ)

omit [TopologicalSpace X] in
theorem minorant_le_rate (G F : ℕ→X→ℝ) (D : X→ℝ) (K E : ℝ)
    (hCorr : ∀ n : ℕ,0<n→∀ x,(G n x-K)/(n:ℝ)≤D x)
    (hClose : ∀ n x,|F n x-G n x|≤E) (n : ℕ) (hn : 0<n) (x : X) :
    minorant F K E n x≤D x := by
  apply le_trans _ (hCorr n hn x)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [(abs_le.mp (hClose n x)).2]

omit [TopologicalSpace X] in
theorem minorant_tendsto_rate (G F : ℕ→X→ℝ) (D : X→ℝ) (K E : ℝ)
    (hG : ∀ x,Tendsto (fun n : ℕ=>G n x/(n:ℝ)) atTop (𝓝 (D x)))
    (hClose : ∀ n x,|F n x-G n x|≤E) (x : X) :
    Tendsto (fun n : ℕ=>minorant F K E n x) atTop (𝓝 (D x)) := by
  have h1 : Tendsto (fun n : ℕ=>G n x/(n:ℝ)-(K+2*E)/(n:ℝ)) atTop (𝓝 (D x)) := by
    simpa only [sub_zero] using (hG x).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ=>G n x/(n:ℝ)-K/(n:ℝ)) atTop (𝓝 (D x)) := by
    simpa only [sub_zero] using (hG x).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · apply Eventually.of_forall
    intro n
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [(abs_le.mp (hClose n x)).1]
  · apply Eventually.of_forall
    intro n
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [(abs_le.mp (hClose n x)).2]

omit [TopologicalSpace X] in
theorem continuous_minorant_witness (G F : ℕ→X→ℝ) (D : X→ℝ) (K E : ℝ)
    (hG : ∀ x,Tendsto (fun n : ℕ=>G n x/(n:ℝ)) atTop (𝓝 (D x)))
    (hClose : ∀ n x,|F n x-G n x|≤E) (x : X) {d : ℝ} (hd : d<D x) :
    ∃ n : ℕ,0<n ∧ d<minorant F K E n x :=
  ((eventually_gt_atTop 0).and ((minorant_tendsto_rate G F D K E hG hClose x).eventually (isOpen_Ioi.mem_nhds hd))).exists

theorem lowerSemicontinuous_rate (G F : ℕ→X→ℝ) (D : X→ℝ) (K E : ℝ)
    (hG : ∀ x,Tendsto (fun n : ℕ=>G n x/(n:ℝ)) atTop (𝓝 (D x)))
    (hCorr : ∀ n : ℕ,0<n→∀ x,(G n x-K)/(n:ℝ)≤D x)
    (hClose : ∀ n x,|F n x-G n x|≤E) (hF : ∀ n,Continuous (F n)) :
    LowerSemicontinuous D := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro d
  have he : D ⁻¹' Ioi d=⋃ n : ℕ,⋃ _ : 0<n,(minorant F K E n) ⁻¹' Ioi d := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn,h⟩ := continuous_minorant_witness G F D K E hG hClose x hx
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hn,h⟩⟩
    · intro hx
      rcases mem_iUnion.mp hx with ⟨n,hn⟩
      rcases mem_iUnion.mp hn with ⟨hp,h⟩
      exact (show d<minorant F K E n x from h).trans_le (minorant_le_rate G F D K E hCorr hClose n hp x)
  rw [he]
  exact isOpen_iUnion fun n=>isOpen_iUnion fun _=>isOpen_Ioi.preimage (((hF n).sub continuous_const).sub continuous_const |>.div_const (n:ℝ))

end MultiplicativeConvolutions.EntropyContinuousMinorants

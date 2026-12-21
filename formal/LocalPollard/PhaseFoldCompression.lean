import LocalPollard.PhaseFoldTriple
import LocalPollard.PeriodicScoreCompression

/-! Compress the full and final cells even if the final cell is denser. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

variable {θ r p x q y a u : ℝ}

private theorem weight_nn (hθ : θ ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ 1-θ*r :=
  sub_nonneg.mpr ((mul_le_of_le_one_left hr.1 hθ).trans hr.2)

/-- The last cell is sampled independently. There is no constraint x ≤ p. -/
theorem center (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc 0 θ) :
    ∃ u ∈ Icc (0 : ℝ) 1, foldedMass θ r u = splitMass θ r p x := by
  have hc : Continuous (foldedMass θ r) := by
    unfold foldedMass tent
    fun_prop
  have hw := weight_nn hθ.2 hr
  refine intermediate_value_Icc zero_le_one hc.continuousOn ⟨?_,?_⟩
  · rw [foldedMass_eq, min_eq_left hθ.1]
    unfold splitMass
    linarith only [mul_nonneg hw hp.1, mul_nonneg hr.1 hx.1]
  · rw [foldedMass_eq, min_eq_right hθ.2]
    unfold splitMass
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2 hw) (mul_le_mul_of_nonneg_left hx.2 hr.1)

private theorem row_lower (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc 0 θ)
    (hu : u ∈ Icc (0 : ℝ) 1) (he : foldedMass θ r u = splitMass θ r p x)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    rowCost θ r u (min u θ) q a ≤ rowCost θ r p x q a := by
  have h₁ := mul_le_mul_of_nonneg_left
    (arcCost_support hu.1 hp.1 hq ha) (weight_nn hθ.2 hr)
  have h₂ := mul_le_mul_of_nonneg_left
    (arcCost_support (le_min hu.1 hθ.1) hx.1 hq ha) hr.1
  have h₃ : r * (min u θ-x) * (marginal u q a - marginal (min u θ) q a) ≥ 0 := by
    rcases le_total u θ with h|h
    · rw [min_eq_left h, sub_self, mul_zero]
    · have hm : marginal (min u θ) q a ≤ marginal u q a + 0 := by
        apply marginal_shift (le_refl 0) <;> linarith only [min_le_left u θ]
      rw [add_zero] at hm
      exact mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr (le_min (hx.2.trans h) hx.2)))
        (sub_nonneg.mpr hm)
  rw [foldedMass_eq] at he
  unfold splitMass at he
  unfold rowCost
  linarith only [h₁,h₂,h₃,congrArg (fun z : ℝ => z*marginal u q a) he]

private theorem left_lower (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc 0 θ)
    (hu : u ∈ Icc (0 : ℝ) 1) (he : foldedMass θ r u = splitMass θ r p x)
    (hq : q ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc 0 θ) (ha : a ∈ Icc (0 : ℝ) 1) :
    splitCost θ r u (min u θ) q y a ≤ splitCost θ r p x q y a :=
  add_le_add
    (mul_le_mul_of_nonneg_left (row_lower hθ hr hp hx hu he hq ha) (weight_nn hθ.2 hr))
    (mul_le_mul_of_nonneg_left (row_lower hθ hr hp hx hu he ⟨hy.1,hy.2.trans hθ.2⟩ ha) hr.1)

theorem compress (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc 0 θ)
    (hq : q ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc 0 θ) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      foldedMass θ r u = splitMass θ r p x ∧ foldedMass θ r v = splitMass θ r q y ∧
      layerCost θ r u v a ≤ splitCost θ r p x q y a := by
  obtain ⟨u,hu,he⟩ := center hθ hr hp hx
  obtain ⟨v,hv,hf⟩ := center hθ hr hq hy
  refine ⟨u,hu,v,hv,he,hf,?_⟩
  apply le_trans _ (left_lower hθ hr hp hx hu he hq hy ha)
  rw [layerCost_eq, splitCost_swap, splitCost_swap θ r u (min u θ) q y]
  exact left_lower hθ hr hq hy hv hf hu ⟨le_min hu.1 hθ.1, min_le_right _ _⟩ ha

end LocalPollard.PhaseFold

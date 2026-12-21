import LocalPollard.PeriodicScoreSupremum

/-! Compression of an arbitrary admissible split into two nested centered
lengths. The two marginal supporting lines avoid differentiating at corners. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def Split (θ p x : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ x ∧ x ≤ p ∧ x ≤ θ

def splitMass (θ r p x : ℝ) : ℝ := (1-θ*r)*p + r*x

def rowCost (θ r p x q a : ℝ) : ℝ :=
  (1-θ*r)*arcCost p q a + r*arcCost x q a

def splitCost (θ r p x q y a : ℝ) : ℝ :=
  (1-θ*r)*rowCost θ r p x q a + r*rowCost θ r p x y a

variable {θ r p x q y a u v : ℝ}

theorem foldedMass_eq (θ r p : ℝ) :
    foldedMass θ r p = splitMass θ r p (min p θ) := by
  unfold foldedMass tent splitMass
  ring

theorem splitCost_swap (θ r p x q y a : ℝ) :
    splitCost θ r p x q y a = splitCost θ r q y p x a := by
  unfold splitCost rowCost
  rw [arcCost_swap p q,arcCost_swap p y,arcCost_swap x q,arcCost_swap x y]
  ring

theorem layerCost_eq (θ r p q a : ℝ) :
    layerCost θ r p q a = splitCost θ r p (min p θ) q (min q θ) a := by
  unfold layerCost splitCost rowCost
  ring

theorem split_center (hθ : 0 ≤ θ) (hp : p ∈ Icc (0 : ℝ) 1) :
    Split θ p (min p θ) :=
  ⟨hp,le_min hp.1 hθ,min_le_left _ _,min_le_right _ _⟩

theorem Split.incomplete (hx : Split θ p x) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.2.1,hx.2.2.1.trans hx.1.2⟩

private theorem fullWeight_nn (hθ : θ ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ 1-θ*r :=
  sub_nonneg.mpr ((mul_le_of_le_one_left hr.1 hθ).trans hr.2)

theorem Split.center (hx : Split θ p x) (hθ : θ ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc x p, foldedMass θ r u = splitMass θ r p x := by
  have hc : Continuous (foldedMass θ r) := by
    unfold foldedMass tent
    fun_prop
  have hl : foldedMass θ r x ≤ splitMass θ r p x := by
    rw [foldedMass_eq,min_eq_left hx.2.2.2]
    unfold splitMass
    linarith only [mul_le_mul_of_nonneg_left hx.2.2.1 (fullWeight_nn hθ hr)]
  have hu : splitMass θ r p x ≤ foldedMass θ r p := by
    rw [foldedMass_eq]
    unfold splitMass
    linarith only [mul_le_mul_of_nonneg_left (le_min hx.2.2.1 hx.2.2.2) hr.1]
  exact intermediate_value_Icc hx.2.2.1 hc.continuousOn ⟨hl,hu⟩

private theorem row_compress (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : Split θ p x) (hu : u ∈ Icc x p) (he : foldedMass θ r u = splitMass θ r p x)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    rowCost θ r u (min u θ) q a ≤ rowCost θ r p x q a := by
  have hl : 0 ≤ u := hx.2.1.trans hu.1
  have hw : x ≤ min u θ := le_min hu.1 hx.2.2.2
  have hm : marginal (min u θ) q a ≤ marginal u q a + 0 := by
    apply marginal_shift (le_refl 0) <;> linarith only [min_le_left u θ]
  have h₁ := mul_le_mul_of_nonneg_left
    (arcCost_support hl hx.1.1 hq ha) (fullWeight_nn hθ.2 hr)
  have h₂ := mul_le_mul_of_nonneg_left
    (arcCost_support (le_min hl hθ.1) hx.2.1 hq ha) hr.1
  have h₃ := mul_le_mul_of_nonneg_left hm (mul_nonneg hr.1 (sub_nonneg.mpr hw))
  rw [foldedMass_eq] at he
  unfold splitMass at he
  unfold rowCost
  linarith only [h₁,h₂,h₃,congrArg (fun z : ℝ => z*marginal u q a) he]

private theorem split_compress_left (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : Split θ p x) (hu : u ∈ Icc x p) (he : foldedMass θ r u = splitMass θ r p x)
    (hy : Split θ q y) (ha : a ∈ Icc (0 : ℝ) 1) :
    splitCost θ r u (min u θ) q y a ≤ splitCost θ r p x q y a :=
  add_le_add
    (mul_le_mul_of_nonneg_left (row_compress hθ hr hx hu he hy.1 ha) (fullWeight_nn hθ.2 hr))
    (mul_le_mul_of_nonneg_left (row_compress hθ hr hx hu he hy.incomplete ha) hr.1)

/-- The main and incomplete layers can be re-centered simultaneously while
preserving the two input masses and decreasing the four-term lower bound. -/
theorem split_compress (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : Split θ p x) (hy : Split θ q y) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      foldedMass θ r u = splitMass θ r p x ∧ foldedMass θ r v = splitMass θ r q y ∧
      layerCost θ r u v a ≤ splitCost θ r p x q y a := by
  obtain ⟨u,hu,he⟩ := hx.center hθ.2 hr
  obtain ⟨v,hv,hf⟩ := hy.center hθ.2 hr
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hx.2.1.trans hu.1,hu.2.trans hx.1.2⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hy.2.1.trans hv.1,hv.2.trans hy.1.2⟩
  refine ⟨u,hu',v,hv',he,hf,?_⟩
  apply le_trans _ (split_compress_left hθ hr hx hu he hy ha)
  rw [layerCost_eq, splitCost_swap, splitCost_swap θ r u (min u θ) q y]
  exact split_compress_left hθ hr hy hv hf (split_center hθ.1 hu') ha

end LocalPollard.PeriodicScore

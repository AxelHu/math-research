import LocalPollard.PeriodicScoreTaylor

/-! Uniform algebraic expansion of the four-term cost. Inputs and the test are
parametrized by their full-period lengths p, q, a and the actual test lower bound b. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

/-- Weighted sum of four costs after centering both input arcs. -/
def layerCost (θ r p q a : ℝ) : ℝ :=
  (1-θ*r)^2*arcCost p q a +
  r*(1-θ*r)*(arcCost (min p θ) q a + arcCost p (min q θ) a) +
  r^2*arcCost (min p θ) (min q θ) a

def correction (θ p q a : ℝ) : ℝ :=
  θ^2*arcCost p q a -
  θ*(arcCost (min p θ) q a + arcCost p (min q θ) a) +
  arcCost (min p θ) (min q θ) a

def layerGap (θ r p q a b : ℝ) : ℝ :=
  arcCost (foldedMass θ r p) (foldedMass θ r q) b - layerCost θ r p q a

variable {θ p q a b r : ℝ}

theorem correction_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    correction θ p q a ∈ Icc (-1 : ℝ) 1 := by
  have hx : min p θ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hp.1 hθ.1, (min_le_left _ _).trans hp.2⟩
  have hy : min q θ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hq.1 hθ.1, (min_le_left _ _).trans hq.2⟩
  have hc := arcCost_bounds hp hq ha
  have hb := arcCost_bounds hp hy ha
  have hd := arcCost_bounds hx hy ha
  have h₁ := arcCost_mono hx.1 (min_le_left p θ) hq ha
  have h₂ := arcCost_mono hy.1 (min_le_left q θ) hp ha
  have h₃ := arcCost_mono hy.1 (min_le_left q θ) hx ha
  rw [arcCost_swap (min q θ) p,arcCost_swap q p] at h₂
  rw [arcCost_swap (min q θ) (min p θ),arcCost_swap q (min p θ)] at h₃
  unfold correction
  constructor
  · have ht := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hθ.1
    linarith only [ht,hd.1,hc.2,mul_nonneg (sq_nonneg (θ-1)) hc.1]
  · have ht := mul_le_mul_of_nonneg_left h₃ hθ.1
    have hu := mul_le_of_le_one_right (sq_nonneg θ) hc.2
    have hv := mul_le_of_le_one_right (sub_nonneg.mpr hθ.2) hd.2
    linarith only [ht,hu,hv,mul_nonneg hθ.1 hb.1,mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)]

theorem layerGap_identity (θ r p q a b : ℝ) :
    layerGap θ r p q a b - (r*leading θ p q a + (b-a)*marginal a p q) =
      remainder p q a (foldedMass θ r p) (foldedMass θ r q) b - r^2*correction θ p q a := by
  unfold layerGap layerCost leading gain remainder correction foldedMass
  rw [arcCost_swap q p a, arcCost_swap (min q θ) p a]
  ring

theorem layerGap_error (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hba : b ≤ a) (hab : a-b ≤ r) :
    layerGap θ r p q a b - (r*leading θ p q a + (b-a)*marginal a p q) ∈
      Icc (-(3*r^2)/2) (7*r^2/4) := by
  obtain ⟨hx,h₁,h₃⟩ := foldedMass_bounds hθ hr hp
  obtain ⟨hy,h₂,h₄⟩ := foldedMass_bounds hθ hr hq
  have he := remainder_bounds hp hq ha hx hy hb hr.1 h₁ h₂ hba
    (by linarith only [h₃,h₄]) hab
  have hc := correction_bounds hθ hp hq ha
  rw [layerGap_identity]
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_left hc.2 (sq_nonneg r)]
  · linarith only [he.2,mul_le_mul_of_nonneg_left hc.1 (sq_nonneg r)]

theorem exact_error (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    layerGap θ r p q a a - r*leading θ p q a ∈ Icc (-(3*r^2)/2) (7*r^2/4) := by
  simpa only [sub_self,zero_mul,add_zero] using layerGap_error hθ hr hp hq ha ha le_rfl
    (by linarith only [hr.1])

theorem unsaturated_error (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    layerGap θ r p q a (a*(1-θ*r)) - r*shortLeading θ p q a ∈
      Icc (-(3*r^2)/2) (7*r^2/4) := by
  have htr := mul_le_of_le_one_left hr.1 hθ.2
  have htr' := mul_nonneg hθ.1 hr.1
  have hb : a*(1-θ*r) ≤ a :=
    mul_le_of_le_one_right ha.1 (sub_le_self _ htr')
  have hb' : a*(1-θ*r) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 (sub_nonneg.mpr (htr.trans hr.2)),hb.trans ha.2⟩
  have hd : a-a*(1-θ*r) ≤ r := by
    linarith only [mul_le_of_le_one_left htr' ha.2,htr]
  have he := layerGap_error hθ hr hp hq ha hb' hb hd
  rw [show r*shortLeading θ p q a =
    r*leading θ p q a + (a*(1-θ*r)-a)*marginal a p q by unfold shortLeading charge; ring]
  exact he

end LocalPollard.PeriodicScore

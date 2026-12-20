import DerivativeDecay.Frame
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From second derivatives to the finite loss test

The maps are centred at the anchor and differentiated on the segments
from zero to the sampled displacements. The target of the derivative
is the representation space, after applying the relative matrix to q.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem second_order_bound (f : V → E) (D : V → V →L[ℝ] E)
    (DD : V → V →L[ℝ] (V →L[ℝ] E)) (v : V) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z ∈ segment ℝ 0 v, HasFDerivAt f (D z) z)
    (hDD : ∀ z ∈ segment ℝ 0 v, HasFDerivAt D (DD z) z)
    (hbound : ∀ z ∈ segment ℝ 0 v, ‖DD z‖ ≤ K) :
    ‖f v - f 0 - D 0 v‖ ≤ K * ‖v‖ ^ 2 := by
  have hc : Convex ℝ (segment ℝ (0 : V) v) := convex_segment _ _
  have hl := left_mem_segment ℝ (0 : V) v
  have hr := right_mem_segment ℝ (0 : V) v
  have hlip (z : V) (hz : z ∈ segment ℝ 0 v) : ‖D z - D 0‖ ≤ K * ‖v‖ := by
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hDD x hx).hasFDerivWithinAt) hbound hl hz
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa using norm_sub_le_of_mem_segment hz) hK)
  have hb := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hD z hz).hasFDerivWithinAt) hlip hl hr
  simpa only [sub_zero, sq, mul_assoc] using hb

namespace Block

variable {Y K : Type*} [Fintype Y] [Fintype K]
  {T : Block X J E} {Q : Set X} {B C R r : ℝ}

/-- Local charts may depend on the branch and vector. The same chart
has to work for all the sample points in this one parent. -/
structure Charts (D : T.LinearTests Q Y K V B C) (R : ℝ) where
  f : J → E → V → E
  df : J → E → V → V →L[ℝ] E
  ddf : J → E → V → V →L[ℝ] (V →L[ℝ] E)
  origin : ∀ j q, f j q 0 = q
  value : ∀ j q y,
    f j q (D.displacement y) = T.relative D.anchor (D.point y) j q
  linear : ∀ j q v, df j q 0 v = D.derivative j v q
  first : ∀ j q y z, z ∈ segment ℝ 0 (D.displacement y) →
    HasFDerivAt (f j q) (df j q z) z
  second : ∀ j q y z, z ∈ segment ℝ 0 (D.displacement y) →
    HasFDerivAt (df j q) (ddf j q z) z
  bound : ∀ j q, ‖q‖ ≤ 1 → ∀ y z, z ∈ segment ℝ 0 (D.displacement y) →
    ‖ddf j q z‖ ≤ R

variable {D : T.LinearTests Q Y K V B C}

def Charts.frame (S : Charts D R) (hR : 0 ≤ R)
    (hr : ∀ y, R * ‖D.displacement y‖ ^ 2 ≤ r) :
    T.Frame Q Y K V B C r where
  toLinearTests := D
  taylor := by
    intro y j q hq
    have h := second_order_bound (S.f j q) (S.df j q) (S.ddf j q) (D.displacement y)
      hR (S.first j q y) (S.second j q y) (S.bound j q hq y)
    rw [S.value, S.origin, S.linear] at h
    exact h.trans (hr y)

omit [Nonempty J] in
theorem Charts.detects (S : Charts D R) (hR : 0 ≤ R)
    (hsize : ∀ y, R * ‖D.displacement y‖ ^ 2 ≤ r)
    {g : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hbudget : (Fintype.card K : ℝ) * (C * (g + r)) ^ 2 < B ^ 2 / 4) :
    T.Detects Q g :=
  (S.frame hR hsize).detects hg hr hbudget

end Block

end
end DerivativeDecay

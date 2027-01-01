import ECArea

/-! # Cap updates, tail costs and the signed spatial test -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


variable {ι : Type*} [Fintype ι]

/-- Distinct letters. The cost of updating one entry is controlled
by the sum of the other clipped entries, even for a large jump. -/
lemma change_at_one {R x y S : ℝ} 
    (hxy : x ≤ y) (hs : 0 ≤ S) :
    0 ≤ max (S+min y R-R) 0 - max (S+min x R-R) 0 ∧
    max (S+min y R-R) 0 - max (S+min x R-R) 0 ≤ S := by
  constructor
  · apply sub_nonneg.mpr
    apply max_le_max _ le_rfl
    linarith only [min_le_min hxy (le_refl R)]
  have hu : max (S+min y R-R) 0 ≤ S := max_le
    (by linarith only [min_le_right y R]) hs
  linarith only [hu,le_max_right (S+min x R-R) 0]

/-- On the tail of the cap area the third index costs at most
two mixed cubic terms. -/
lemma triple (x y z : ℝ) (hz : 0 ≤ z) :
    2*(z*(x*y)) ≤ x^2*z + y^2*z := by
  linarith only [mul_nonneg (sq_nonneg (x-y)) hz]

/-- When the two distinct indices are fixed, no diagonal cube is
needed, including when the third index repeats one of them. -/
lemma pair_tail {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < R)
    (a : ι → ℝ) (hs : R ≤ ∑ k, a k) :
    x*y ≤ (∑ k, (x*y)*(a k))/R := by
  rw [le_div_iff₀ hr,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg hx hy)

/-- At a negative coefficient of the tilted pushforward of the
stationary law, a positive right hand side cannot give a multiple of
the stationary law after solving the resolvent. -/
theorem signed_test {R S C P L k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k) (hL : 0 < L) (hP : P < 0)
    (hS : S = -k*L) (hR : -R+S*P = -C) :
    0 < (-k*L)*P ∧ (-k*L)*P ≤ R := by
  have hh := mul_pos_of_neg_of_neg (show -k*L < 0 from
    mul_neg_of_neg_of_pos (neg_neg_of_pos hk) hL) hP
  exact ⟨hh,by rw [hS] at hR; linarith only [hR,hC]⟩

/-- Finite-error version of the same test. C is the positive
accumulated loss, and E pays for moving the integration interval. -/
theorem finite_witness {R S C P L k E : ℝ}
    (hC : 0 ≤ C) (hP : P < 0) (hS : S ≤ -k*L)
    (hR : -R+S*P ≤ -C+E) :
    (-k*L)*P-E ≤ R := by
  linarith only [hC,hR,mul_le_mul_of_nonpos_right hS hP.le]

lemma coefficient {P q Q z : ℝ} (hp : 1 < P) (hq : 0 < q)
    (hf : P-1=(z-1)^2*Q) :
    0 < q/(P-1) ∧ q/(P-1) = (q/Q)/(1-z)^2 := by
  have hpos : 0 < P-1 := sub_pos.mpr hp
  refine ⟨by positivity,?_⟩
  rw [hf,show (1-z)^2=(z-1)^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end ContactLaw
end

import RestrictionMoments.Cross

/-!
# Cost of superposing a new affine layer on existing bins
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {A B : Finset ℝ} {x : E → Space J} {a w : E → ℝ}
    {d T M v : ℝ} {q : ℕ}

def overlapConstant (v : ℝ) := (v+1) * (2 : ℝ)^v

theorem power_increment {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) (hv : 0 < v) :
    (p+y)^(v+1) - p^(v+1) ≤ overlapConstant v * (p^v*y + y^(v+1)) := by
  have h := increment hp (le_add_of_nonneg_right hy) le_rfl
    (show 1 ≤ v+1 by linarith)
  rw [add_sub_cancel_right, add_sub_cancel_left] at h
  have he := two_term hp hy zero_le_one hv
  norm_num at he
  apply (sub_le_iff_le_add'.mpr h).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ v+1)) hy).trans
  unfold overlapConstant
  rw [Real.rpow_add_of_nonneg hy hv.le zero_le_one, Real.rpow_one]
  exact le_of_eq (by ring)

def extra (g : E → ℝ) (w : E → ℝ) (s : Finset ℝ) (p : ℝ → ℝ) (v : ℝ) :=
  ∑ t ∈ s, ((p t + mass g w t)^(v+1) - p t ^ (v+1))

theorem extra_nonneg (hw : ∀ i, 0 ≤ w i) (g : E → ℝ)
    (s : Finset ℝ) {p : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hv : 0 < v) :
    0 ≤ extra g w s p v :=
  sum_nonneg fun t _ => sub_nonneg.mpr (Real.rpow_le_rpow (hp t)
    (le_add_of_nonneg_right (mass_nonneg hw g t)) (by positivity))

theorem extra_le (hw : ∀ i, 0 ≤ w i) (g : E → ℝ)
    (s : Finset ℝ) {p : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hv : 0 < v) :
    extra g w s p v ≤ overlapConstant v *
      ((∑ t ∈ s, p t ^ v * mass g w t) + realPowerSum g w (v+1)) := by
  have hC : 0 ≤ overlapConstant v := by unfold overlapConstant; positivity
  refine (sum_le_sum (s := s) fun t _ => power_increment (hp t) (mass_nonneg hw g t) hv).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (bin_sum_le hw g s (fun y => y ^ (v+1)) (fun _ h => Real.rpow_nonneg h _)
      (Real.zero_rpow (by positivity)))) hC

def extraCost (s : Finset ℝ) (p : ℝ → ℝ) (w : E → ℝ)
    (D H q : ℕ) (d T v : ℝ) := overlapConstant v *
  (d * (∑ t ∈ s, p t ^ (v+1)) + (T / H / d)^v * T +
    binConstant D q v * ((∑ i, w i ^ (v+1)) + T * (T / H)^v))

theorem Table.overlay (P : Table A x a w T M) (hB : 0 < B.card)
    (hx : ∀ i, x i ≠ 0) (hT : 0 < T)
    (s : Finset ℝ) (p : ℝ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : 0 < d) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    (∑ u : J → B, extra (shifted x a (sample u)) w s p v) ≤
      (Fintype.card (J → B) : ℝ) * extraCost s p w A.card B.card q d T v := by
  have hC : 0 ≤ overlapConstant v := by unfold overlapConstant; positivity
  apply (sum_le_sum fun u _ => extra_le P.nonneg (shifted x a (sample u)) s hp hv).trans
  rw [← mul_sum, sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (cross_budget hB hx P.nonneg P.total a s p hp hd hv)
    (P.real_bound hB hT hv hq)) hC).trans
  unfold extraCost
  exact le_of_eq (by ring)

/-- Simultaneous selection with gaps and a coefficient one on the entire
old profile. The target set and profile are independent of the choice. -/
theorem Table.overlay_choice (P : Table A x a w T M) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hx : ∀ i, x i ≠ 0) (hT : 0 < T)
    (s : Finset ℝ) (p : ℝ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : 0 < d) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    ∃ u : J → B, Spaced G u ∧
      (∑ t ∈ s, (p t + mass (shifted x a (sample u)) w t)^(v+1)) ≤
        (∑ t ∈ s, p t ^ (v+1)) + 2 * extraCost s p w A.card B.card q d T v := by
  have hB := lt_of_le_of_lt (Nat.zero_le _) hG
  obtain ⟨u, hu, he⟩ := select_spaced G hG _
    (fun u => extra_nonneg P.nonneg (shifted x a (sample u)) s hp hv)
    (P.overlay hB hx hT s p hp hd hv hq)
  unfold extra at he
  rw [sum_sub_distrib] at he
  exact ⟨u, hu, sub_le_iff_le_add'.mp he⟩

end
end RestrictionMoments

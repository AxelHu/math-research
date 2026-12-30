module
public import CommutingLifts.PointedBlocksData

/-!
# Identifying the rank and leading mass from a bounded sample of the odd layers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Series

open Polynomial

variable {K : Type*} [Field K] {m r t R : ℕ} {s u : PowerSeries K} {a b : K}

theorem Model.raise (h : Model m r s a) (hR : r ≤ R) :
    Model m R s (if r = R then a else 0) := by
  obtain ⟨A, hA, ha, hs⟩ := h
  let f := (period m : K[X]) ^ (R - r)
  refine ⟨f * A, ?_, ?_, ?_⟩
  · have h₁ : f.natDegree ≤ (R - r) * m :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ (period_bound m))
    have h₂ := Nat.add_lt_add_of_le_of_lt h₁ hA
    rw [← Nat.add_mul, show R - r + (r + 1) = R + 1 by omega] at h₂
    exact lt_of_le_of_lt natDegree_mul_le h₂
  · rw [eval_mul, ha]
    unfold f
    rw [eval_pow, period_root]
    rcases hR.eq_or_lt with he | he
    · simp [he]
    · rw [zero_pow (Nat.sub_pos_of_lt he).ne', zero_mul, ite_eq_right he.ne]
  · unfold f
    rw [Polynomial.coe_mul, Polynomial.coe_pow, hs, ← mul_assoc,
      ← pow_add, show R - r + (r + 1) = R + 1 by omega]

def agrees (s u : PowerSeries K) (n : ℕ) : Prop :=
  ∀ j < n, PowerSeries.coeff j s = PowerSeries.coeff j u

theorem multiply {n : ℕ} (h : agrees s u n) (f : PowerSeries K) :
    agrees (f * s) (f * u) n := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun v hv => ?_
  have he := mem_antidiagonal.mp hv
  rw [h v.2 (by omega)]

theorem short {A B : K[X]} {n : ℕ} (ha : A.natDegree < n) (hb : B.natDegree < n)
    (h : agrees (A : PowerSeries K) B n) : A = B := by
  ext j
  by_cases h' : j < n
  · simpa only [Polynomial.coeff_coe] using h j h'
  · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (le_of_not_gt h')),
      coeff_eq_zero_of_natDegree_lt (hb.trans_le (le_of_not_gt h'))]

theorem identity (hs : Model m r s a) (hu : Model m t u b)
    (hr : r ≤ R) (ht : t ≤ R) (h : agrees s u ((R + 1) * m)) :
    (if r = R then a else 0) = (if t = R then b else 0) := by
  obtain ⟨A, hA, ha, h₁⟩ := hs.raise hr
  obtain ⟨B, hB, hb, h₂⟩ := hu.raise ht
  have he := short hA hB (by rw [h₁, h₂]; exact multiply h _)
  exact ha.symm.trans ((congrArg (eval 1) he).trans hb)

theorem identify (hs : Model m r s a) (hu : Model m t u b)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≤ R) (ht : t ≤ R) (h : agrees s u ((R + 1) * m)) :
    r = t ∧ a = b := by
  have hw := Nat.mul_le_mul_right m (Nat.succ_le_succ (max_le hr ht))
  have he := identity hs hu (le_max_left r t) (le_max_right r t)
    (fun j hj => h j (hj.trans_le hw))
  rcases lt_trichotomy r t with hlt | heq | hgt
  · rw [max_eq_right hlt.le, ite_eq_right hlt.ne, ite_eq_left rfl] at he
    exact (hb he.symm).elim
  · exact ⟨heq, by simpa [heq] using he⟩
  · rw [max_eq_left hgt.le, ite_eq_left rfl, ite_eq_right hgt.ne] at he
    exact (ha he).elim

/-- Unscaled leading sums as well as the rank are uniquely determined. -/
theorem leading [CharZero K] (hm : 0 < m)
    (hs : Model m r s ((2 : K) ^ (r - 2) * (m : K) ^ (r + 1) * a))
    (hu : Model m t u ((2 : K) ^ (t - 2) * (m : K) ^ (t + 1) * b))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≤ R) (ht : t ≤ R) (h : agrees s u ((R + 1) * m)) :
    r = t ∧ a = b := by
  have h₀ (j : ℕ) : (2 : K) ^ (j - 2) * (m : K) ^ (j + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
  obtain ⟨he, h'⟩ := identify hs hu (mul_ne_zero (h₀ r) ha)
    (mul_ne_zero (h₀ t) hb) hr ht h
  subst t
  exact ⟨rfl, mul_left_cancel₀ (h₀ _) h'⟩

end Series

end PointedBlocks

end
end CommutingLifts

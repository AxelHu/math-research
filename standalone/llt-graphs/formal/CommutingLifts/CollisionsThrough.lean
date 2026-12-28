module
public import CommutingLifts.CollisionsMarks
public import CommutingLifts.CumulantsMainLLT

/-!
# Cumulative integer coefficients and a positive divided difference
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Finset Polynomial Cumulants Cumulants.Alternant
open scoped Classical

namespace Cumulative

def through (n : ℕ) : ℤ[X] →+ ℤ where
  toFun p := ∑ i ∈ range (n+1), p.coeff i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem through_pow (n i : ℕ) : through n (X^i) = if i ≤ n then 1 else 0 := by
  change (∑ j ∈ range (n+1), (X^i : ℤ[X]).coeff j) = _
  simp [Polynomial.coeff_X_pow]

theorem through_zero (p : ℤ[X]) : through 0 p = p.coeff 0 := by
  change (∑ i ∈ range 1, p.coeff i) = _
  simp

theorem through_step (p : ℤ[X]) (n : ℕ) :
    through (n+1) p = through n p + p.coeff (n+1) :=
  Finset.sum_range_succ _ _

theorem through_stable (p : ℤ[X]) {n : ℕ} (h : p.natDegree ≤ n) :
    through n p = p.eval 1 := by
  change (∑ i ∈ range (n+1), p.coeff i) = _
  rw [eval_eq_sum_range]
  simp only [one_pow,mul_one]
  symm
  apply Finset.sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Nat.le_of_not_lt (mt mem_range.mpr hi)))

theorem through_ext {p q : ℤ[X]} (h : ∀ n, through n p = through n q) : p = q := by
  ext n
  cases n with
  | zero => simpa only [through_zero] using h 0
  | succ n =>
    have he := h (n+1)
    rw [through_step,through_step,h n] at he
    exact add_left_cancel he

theorem through_diff (p : ℤ[X]) (n : ℕ) : through n ((X-1)*p) = - p.coeff n := by
  rw [sub_mul,one_mul,map_sub]
  induction n with
  | zero => rw [through_zero,through_zero,coeff_X_mul_zero,zero_sub]
  | succ n ih =>
    rw [through_step,through_step,coeff_X_mul]
    omega

theorem divide {p q : ℤ[X]} (h : ∀ n, through n q ≤ through n p)
    (he : p.eval 1 = q.eval 1) :
    ∃ r : ℕ[X], (X-1) * r.map (Nat.castRingHom ℤ) = q-p := by
  have hd : X - 1 ∣ q-p := by
    have hz : (q-p).IsRoot 1 := by rw [IsRoot,eval_sub,he,sub_self]
    simpa using (dvd_iff_isRoot.mpr hz)
  obtain ⟨r,hr⟩ := hd
  have hn (n) : 0 ≤ r.coeff n := by
    have h₀ := congrArg (through n) hr
    rw [map_sub,through_diff] at h₀
    have := h n
    omega
  obtain ⟨z,hz⟩ := Alternant.natural r hn
  exact ⟨z,by rw [hz,hr]⟩

end Cumulative

end Collisions

end
end CommutingLifts

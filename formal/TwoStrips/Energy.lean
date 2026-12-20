import TwoStrips.Layer

/-!
# The energy theorems on rational layers

Both estimates are uniform in all multipliers and denominators. No
analytic, recurrence or coprimality condition on the law is assumed.
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {P a d e b m : ℕ} {p : ℤ[X]}

theorem log_two_mul {b : ℕ} (hb : 0 < b) : 1/2 ≤ log (2*(b : ℝ)) := by
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ 2*(b : ℝ) by linarith)
  linarith [Real.log_two_gt_d9]

theorem log_two_mul' {b : ℕ} (hb : 2 ≤ b) : 1 ≤ log (2*(b : ℝ)) := by
  have hb₁ : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2*2)
    (show 2*2 ≤ 2*(b : ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith [Real.log_two_gt_d9]

theorem critical_denominator (he : e ∣ 4*(P+1)*b.totient) (m : ℕ) :
    ((e*b : ℕ) : ℤ) ∣ ((4*b*b.totient : ℕ) : ℤ)*liftMultiplier 2 (-(P : ℤ))^(m+1) := by
  have h : ((e*b : ℕ) : ℤ) ∣ ((4*b*b.totient : ℕ) : ℤ)*((P : ℤ)+1) := by
    have hd : e*b ∣ 4*b*b.totient*(P+1) := by
      rw [show 4*b*b.totient*(P+1) = (4*(P+1)*b.totient)*b by ring]
      exact mul_dvd_mul_right he _
    exact_mod_cast hd
  have h' : (P : ℤ)+1 ∣ liftMultiplier 2 (-(P : ℤ)) := by
    unfold liftMultiplier
    rw [if_pos rfl, sub_neg_eq_add, add_comm]
    exact dvd_mul_left _ _
  exact h.trans (mul_dvd_mul_left _ (dvd_pow h' (by omega)))

theorem critical_relation
    (h : ((e*b : ℕ) : ℤ) ∣ ((P : ℤ)+1)*testedMultiplier (-(P : ℤ)) m p) :
    ((e*b : ℕ) : ℤ) ∣ p.eval (-(P : ℤ))*liftMultiplier 2 (-(P : ℤ))^(m+1) := by
  have he : liftMultiplier 2 (-(P : ℤ)) = (-(P : ℤ))*((P : ℤ)+1) := by
    simp [liftMultiplier, add_comm]
  rw [pow_succ, he]
  unfold testedMultiplier at h
  rw [he] at h
  apply h.trans
  exact ⟨-(P : ℤ), by ring⟩

namespace OrbitLaw

variable {Ω : Type} [Fintype Ω]

theorem prime_to_grid_lower (μ : OrbitLaw P (a*P+1) d Ω) (ha : 2 ≤ a)
    (hd : 2 ≤ d) (ht : scale a ≤ log (2*(d : ℝ)))
    (hgrid : a = 2 → d.Coprime (P+1)) :
    scale a ≤ 1000000000000*(a : ℝ)^2*log (2*(d : ℝ))*μ.energy := by
  by_contra! hE
  obtain ⟨p,h,hlo,hhi⟩ := short_relation ha hd (-(P : ℤ)) ht
  let m := stripWidth a (weight a p)
  let L := windowLength (log (2*(d : ℝ))) (weight a p)
  have hc := μ.low_charge (m := m) (L := L) ha ht hlo hhi rfl rfl hE
  have hn : μ.mean (fun _ => 1) ≤ μ.mean (charge P (a*P+1) a L m) := by
    apply μ.mean_mono
    intro x hx
    exact prime_to_grid_obstruction ha hd (μ.unit_P (by omega)) hgrid ht h hhi rfl rfl hx
  rw [μ.mean_const] at hn
  linarith

/-- Strictly contracting case, including the short denominator regime. -/
theorem contracting_energy (μ : OrbitLaw P (a*P+1) d Ω) (ha : 3 ≤ a) (hd : 2 ≤ d) :
    min 1 (log (a : ℝ) / log (2*(d : ℝ))) / (1000000000000*(a : ℝ)^2) ≤ μ.energy := by
  have ht := log_two_mul' hd
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt (log a) (log (2*(d : ℝ))) with h|h
  · have he : scale a = log a := if_neg (by omega : a ≠ 2)
    have hh := μ.prime_to_grid_lower (by omega : 2 ≤ a) hd (by rwa [he]) (by omega)
    rw [he] at hh
    apply le_trans (min_le_right _ _)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have hd' : (2 : ℝ)*d < a :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
    have hs : (d : ℝ)^2 ≤ 1000000000000 * (a : ℝ)^2 := by nlinarith
    apply le_trans (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_right hs μ.energy_nonneg, μ.trivial_lower hd]

/-- Critical case. The decomposition e*b is characterized by e dividing a
power of P+1, and b being coprime to P+1. This allows b = 1. -/
theorem critical_energy (μ : OrbitLaw P (2*P+1) (e*b) Ω)
    (hd : 0 < e*b) (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (hnot : ¬ e*b ∣ P+1) :
    1 / (4000000000000*log (2*(b : ℝ))) ≤ μ.energy := by
  have hb₀ : 0 < b := Nat.pos_of_mul_pos_left hd
  have ht₀ := log_two_mul hb₀
  rw [div_le_iff₀ (by linarith)]
  by_contra! hE
  have hl : μ.energy < 1/64 := by
    linarith [mul_le_mul_of_nonneg_right ht₀ μ.energy_nonneg]
  have hb₂ := μ.primary_nontrivial he hb hb₀ hnot hl
  have ht : scale 2 ≤ log (2*(b : ℝ)) := by simpa [scale] using log_two_mul' hb₂
  have he' : 1000000000000*((2 : ℕ) : ℝ)^2*log (2*(b : ℝ))*μ.energy < scale 2 := by
    simp only [scale, if_true, Nat.cast_ofNat]
    linarith
  obtain ⟨p,h,hlo,hhi⟩ := short_relation (by decide : 2 ≤ 2) hb₂ (-(P : ℤ)) ht
  let m := stripWidth 2 (weight 2 p)
  let L := windowLength (log (2*(b : ℝ))) (weight 2 p)
  have hc := μ.low_charge (m := m) (L := L) (by decide : 2 ≤ 2) ht hlo hhi rfl rfl he'
  have hq := (Nat.Coprime.coprime_dvd_left (dvd_mul_left b e) (μ.unit_Q hd)).symm
  have hP := Nat.Coprime.coprime_dvd_left (dvd_mul_left b e) (μ.unit_P hd)
  have h₁ := μ.primary_bound he hb hq (by linarith)
  have htest := μ.tested_energy hb₂ ht h hhi rfl rfl hc
  have h₂ := μ.primary_clear he hb (dvd_mul_of_dvd_left h.divides _) htest
  have hD : 0 < 4*b*b.totient := by
    have := Nat.totient_pos.mpr hb₀
    positivity
  have hDb : 4*b*b.totient ≤ 4*b^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.totient_le b)
  obtain ⟨x,hx,hg⟩ := μ.exists_good (lt_trans hc (by norm_num))
  have hUV : ((2 : ℕ) : ℤ) * (-(P : ℤ)) = 1 + (-((2*P+1 : ℕ) : ℤ)) := by
    push_cast
    ring
  exact rational_obstruction (by decide : 2 ≤ 2) hb₂ (dvd_mul_left b e) hUV
    (negative_unit hP) (fun _ => grid_unit hb) ht h hhi
    (show m = _ from rfl) (show L = _ from rfl) (Nat.le_succ m) le_rfl
    (orbit_lifts _ _ x) hx hD hDb (critical_denominator h₁ m) (critical_relation h₂) hg

end OrbitLaw
end
end TwoStrips

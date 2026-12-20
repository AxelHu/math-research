import TwoStrips.Charging

/-!
# Area of the strips and the explicit energy constant
-/

open Real

namespace TwoStrips
noncomputable section

variable {a L m : ℕ} {w t : ℝ}

theorem area_bound (ha : 2 ≤ a) (ht : scale a ≤ t)
    (hw : scale a/2 ≤ w) (hcost : w^2 ≤ 64*t*scale a)
    (hm : m = stripWidth a w) (hL : L = windowLength t w) :
    2*((a : ℝ)+2)^2 * ((L : ℝ)+4*m+1) * (4*(m : ℝ)+1) * scale a ≤
      10000000000 * (a : ℝ)^2 * t := by
  have hA := scale_ge_one ha
  have hA₀ : 0 < scale a := by linarith
  have hw₀ : 0 < w := by linarith
  have ht₀ : 0 < t := by linarith
  have hm₁ : (m : ℝ) < 20*w/scale a + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (by positivity)
  have hmw : (4*(m : ℝ)+1)*scale a ≤ 90*w := by
    have h := (lt_div_iff₀ hA₀).mp (by linarith : (m : ℝ)-1 < 20*w/scale a)
    linarith
  have hmw' : (4*(m : ℝ)+1)*w ≤ 5760*t := by
    apply le_of_mul_le_mul_right _ hA₀
    nlinarith [mul_le_mul_of_nonneg_right hmw hw₀.le]
  have hL₁ : (L : ℝ) < 10000000*t/w+1 := by
    rw [hL]
    exact Nat.ceil_lt_add_one (by positivity)
  have hwt : w ≤ 128*t := by
    apply le_of_mul_le_mul_right _ hA₀
    nlinarith [mul_le_mul_of_nonneg_right hw hw₀.le]
  have hLw : ((L : ℝ)+4*m+1)*w ≤ 10010000*t := by
    have h := (lt_div_iff₀ hw₀).mp (by linarith : (L : ℝ)-1 < 10000000*t/w)
    linarith
  have hs : ((L : ℝ)+4*m+1) * (4*(m : ℝ)+1)*scale a ≤ 900900000*t := by
    linarith [mul_le_mul_of_nonneg_left hmw
      (by positivity : 0 ≤ (L : ℝ)+4*m+1)]
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hsq : ((a : ℝ)+2)^2 ≤ 4*(a : ℝ)^2 := by nlinarith
  have hu := mul_le_mul hsq hs (by positivity) (by positivity)
  linarith [show 0 ≤ (a : ℝ)^2*t by positivity]

namespace OrbitLaw

variable {P Q d b : ℕ} {Ω : Type} [Fintype Ω] (μ : OrbitLaw P Q d Ω)

theorem energy_nonneg : 0 ≤ μ.energy := by
  rw [← μ.mean_const 0]
  exact μ.mean_mono (fun _ _ => sq_nonneg _)

theorem low_charge (ha : 2 ≤ a) (ht : scale a ≤ t)
    (hw : scale a/2 ≤ w) (hcost : w^2 ≤ 64*t*scale a)
    (hm : m = stripWidth a w) (hL : L = windowLength t w)
    (hE : 1000000000000*(a : ℝ)^2*t * μ.energy < scale a) :
    μ.mean (charge P Q a L m) < 1/100 := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  have hu := mul_le_mul_of_nonneg_right (area_bound ha ht hw hcost hm hL) μ.energy_nonneg
  rw [μ.mean_charge]
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith

theorem exists_good (h : μ.mean (charge P Q a L m) < 1) :
    ∃ x, HasOrder d x ∧ GoodStrips a L m (orbitGrid P Q x) := by
  by_contra! hn
  have he : μ.mean (fun _ => 1) ≤ μ.mean (charge P Q a L m) := by
    apply μ.mean_mono
    intro x hx
    exact le_of_not_gt (fun h' => hn x hx (good_of_low_charge h'))
  rw [μ.mean_const] at he
  exact h.not_ge he

theorem low_energy (ha : 2 ≤ a) (ht : scale a ≤ t)
    (hE : 1000000000000*(a : ℝ)^2*t * μ.energy < scale a) :
    μ.energy < 1/64 := by
  have hA : 0 < scale a := by linarith [scale_ge_one ha]
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ht₀ : 0 < t := by linarith
  have h₁ : 64 * scale a ≤ 1000000000000*(a : ℝ)^2*t := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 ≤ (a : ℝ)^2 by nlinarith) ht₀.le]
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith [mul_le_mul_of_nonneg_right h₁ μ.energy_nonneg]

end OrbitLaw
end
end TwoStrips

import TwoStrips.Area
import TwoStrips.PrimaryLaw

/-!
# A second use of the grid-primary estimate

On a good sample the filtered polynomial image is small. Its energy
is then small enough for the primary estimate to clear the remaining
denominator with one extra filter.
-/

open Real Polynomial
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {P Q b m L : ℕ} {U V : ℤ} {p : ℤ[X]} {z x : ℝ} {X : GridValues}

theorem nine_exp_bound : log 9 ≤ 7/3 := by
  have h : (9 : ℝ)^3 ≤ exp ((7 : ℕ)*1) := by
    rw [Real.exp_nat_mul]
    exact le_trans (by norm_num : (9 : ℝ)^3 ≤ (27/10 : ℝ)^7)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hlog := Real.log_le_log (by norm_num) h
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem filtered_moment_small (hUV : (2 : ℤ)*U = 1+V)
    (hx : Lifts U V x X) (hg : GoodStrips 2 L m X)
    (hp : p ≠ 0) (hw : 1/2 ≤ weight 2 p)
    (hwm : 20*weight 2 p ≤ m) (hm : 0 < m) (hr : p.natDegree < L) :
    |moment p.natDegree (fun i => filtered 2 X m i 0) p 0| ≤ 1/9 := by
  have hs := basic_height (by decide : 2 ≤ 2) hp
  simp only [coeffMass, Int.cast_one, one_mul] at hs
  let R := exp (-scale 2 / 3)^m
  have hR : 0 < R := by unfold R; positivity
  have hu : R * exp (2*weight 2 p) ≤ 1/9 := by
    unfold R
    rw [← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1/9),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    simp only [scale, if_true]
    linarith [nine_exp_bound]
  apply le_trans _ ((mul_le_mul_of_nonneg_left hs hR.le).trans hu)
  unfold moment
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [Finset.mem_range] at hi
  rw [zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (filtered_decay (by decide : 2 ≤ 2) hUV hx (hg.axis (by omega : m ≤ m+1)
      hm (show i < L by omega)).1) (abs_nonneg _)

def testedMultiplier (U : ℤ) (m : ℕ) (p : ℤ[X]) : ℤ :=
  p.eval U * liftMultiplier 2 U ^ m

theorem tested_small (hUV : (2 : ℤ)*U = 1+V) (hx : Lifts U V x X)
    (hg : GoodStrips 2 L m X) (hp : p ≠ 0) (hw : 1/2 ≤ weight 2 p)
    (hwm : 20*weight 2 p ≤ m) (hm : 0 < m) (hr : p.natDegree < L) :
    sqDist ((testedMultiplier U m p : ℝ)*x) ≤ 1/81 := by
  have h₁ : Represents U ((liftMultiplier 2 U : ℝ)^m * x)
      (fun i => filtered 2 X m i 0) := by
    intro i
    simpa using hx.filtered 2 m i 0
  let y := moment p.natDegree (fun i => filtered 2 X m i 0) p 0
  have hres : IntegralReal ((testedMultiplier U m p : ℝ)*x-y) := by
    obtain ⟨c,hc⟩ := h₁.residue (p := p) le_rfl 0
    refine ⟨-c, ?_⟩
    unfold y moment testedMultiplier
    rw [Int.cast_neg, ← hc, Int.cast_mul, Int.cast_pow, pow_zero]
    ring
  have hy : |y| ≤ 1/9 := filtered_moment_small hUV hx hg hp hw hwm hm hr
  have he := pow_le_pow_left₀ (abs_nonneg _) ((abs_centered_of_residue hres).trans hy) 2
  rw [sq_abs] at he
  unfold sqDist
  linarith

namespace OrbitLaw

variable {d : ℕ} {Ω : Type} [Fintype Ω] (μ : OrbitLaw P (2*P+1) d Ω)

theorem tested_energy (hb : 2 ≤ b) (ht : scale 2 ≤ log (2*(b : ℝ)))
    (h : LeastRelation 2 b (-(P : ℤ)) p) (hcost : weight 2 p ^ 2 ≤ 64*log (2*(b : ℝ))*scale 2)
    (hm : m = stripWidth 2 (weight 2 p))
    (hL : L = windowLength (log (2*(b : ℝ))) (weight 2 p))
    (hcharge : μ.mean (charge P (2*P+1) 2 L m) < 1/100) :
    μ.imageEnergy (testedMultiplier (-(P : ℤ)) m p) < 1/64 := by
  have hw := least_weight_lower (by decide : 2 ≤ 2) hb ht h
  have h₁ := scale_ge_one (by decide : 2 ≤ 2)
  obtain ⟨hm₀,hwm,_,hL₀,hLr⟩ := min_window (by decide : 2 ≤ 2) h.ne
    (by linarith) ht hcost hm hL
  rw [show scale 2 = 1 by simp [scale], mul_one] at hwm
  have hu : μ.imageEnergy (testedMultiplier (-(P : ℤ)) m p) ≤
      μ.mean (fun x => 1/81 + (1/4) * charge P (2*P+1) 2 L m x) := by
    apply μ.mean_mono
    intro x _
    have h₀ := charge_nonneg P (2*P+1) 2 L m x
    rcases lt_or_ge (charge P (2*P+1) 2 L m x) 1 with hlow|hhigh
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact tested_small (by push_cast; ring) (orbit_lifts P (2*P+1) x)
        (good_of_low_charge hlow) h.ne (by linarith) hwm hm₀ (by omega)
    · exact le_trans (sqDist_le _) (by linarith)
  rw [μ.mean_add (fun _ => 1/81) (fun x => (1/4) * charge P (2*P+1) 2 L m x),
    μ.mean_const, μ.mean_smul (1/4) (charge P (2*P+1) 2 L m)] at hu
  linarith

end OrbitLaw
end
end TwoStrips

import SliceOscillations.Certified.Exponent

/-! Assouad covering estimates and finite Hausdorff measure at the certified exponent, uniformly over all slices. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Covers

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Exponent

variable {a s C : ℝ}

theorem gain (hs : 0 < s) (eq : (125:ℝ)^s = a) {n k : ℕ} {δ R : ℝ} (p : 0 < δ) (h : r n ≤ 125 * R) (l : δ < r (n+k)) :
    a^k ≤ a * (R/δ)^s := by
  have c := mul_le_mul_of_nonneg_right l.le (by positivity : (0:ℝ) ≤ 125^k)
  rw [Scales.add] at c
  have t : (125:ℝ)^k ≤ 125*(R/δ) := by
    rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
    exact c.trans h
  have posR : 0 < R := by
    have u : 0 < r n := mul_pos (by norm_num) (rad_pos _)
    linarith
  have e := Real.rpow_le_rpow (by positivity) t hs.le
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 125),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 125),Real.mul_rpow (by norm_num)
      (div_nonneg posR.le p.le),eq] at e
  exact e

theorem discrete (hs : 0 < s) (eq : (125:ℝ)^s = a) (hc : 0 < C)
    {n : ℕ} {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) (h : r n ≤ 125 * R) :
    ∃ k : ℕ, r (n+k) ≤ δ ∧ C * a^k ≤ (C*a^2) * (R/δ)^s := by
  obtain ⟨k,cover,b⟩ := Scales.cutoff n p
  refine ⟨k,cover,?_⟩
  cases k with
  | zero =>
    have u := Real.one_le_rpow (show 1 ≤ R/δ from (one_le_div p).mpr d) hs.le
    have t : 1 ≤ a := eq ▸ Real.one_le_rpow (by norm_num : 1 ≤ (125:ℝ)) hs.le
    rw [pow_zero]
    exact le_trans (show C * 1 ≤ C * 1^2 * 1 by simp) (by gcongr)
  | succ k =>
    have u := gain hs eq p h (b k (Nat.lt_succ_self _))
    rw [pow_succ]
    calc
      _ ≤ C * (a * (R/δ)^s * a) := by
        have z : 0 < a := eq ▸ Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 125) s
        gcongr
      _ = _ := by ring

theorem from_growth (hs : 0 < s) (eq : (125:ℝ)^s = a) (hc : 0 < C)
    (law : ∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ),
      (count v y U (n+k):ℝ) ≤ C * count v y U n * a^k)
    (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (C*a^2) * (R/δ)^s ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ := by
  obtain ⟨n,sm,b⟩ := Scales.start (p.trans_le d)
  obtain ⟨k,e,h⟩ := discrete hs eq hc p d sm
  obtain ⟨F,c,l,t⟩ := Cover.finite v y (closedBall z R) (n+k)
  refine ⟨F,c,?_,?_⟩
  · have r : 0 < a := eq ▸ Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 125) s
    exact (Nat.cast_le.mpr l).trans ((law v y _ n k).trans
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le
        (by exact_mod_cast Spacing.single v y z b)) (by positivity)).trans h))
  intro x hx
  obtain ⟨w,m,g⟩ := t x hx
  exact ⟨w,m,g.trans e⟩

theorem uniform (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (1125/8) * (R/δ)^power ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ := by
  have u := from_growth power_pos Exponent.identity (by norm_num : (0:ℝ)<10)
    Exponent.refine v y z p d
  rwa [show (10:ℝ)*lam^2 = 1125/8 by norm_num [lam]] at u

theorem sharper (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (11*better^2) * (R/δ)^Exponent.dim ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ :=
  from_growth dim_pos precise (by norm_num) strict_refine v y z p d

end SliceOscillations.Certified.Covers

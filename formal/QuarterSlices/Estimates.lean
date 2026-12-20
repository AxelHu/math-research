import QuarterSlices.Orbit
import SliceOscillations.Certified.Covers

/-! Prefix bounds for arbitrary localization, all scale pairs and vanishing
Hausdorff measure. The finite prefix cutoff may depend on the exponent alone. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace QuarterSlices.Estimates

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open QuarterSlices.Orbit

theorem multiply (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ count v y U n *
      Real.exp (∑ i ∈ Finset.range k, Real.log (bound ((v * spin n) * spin i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p : 0 < (bound (v * spin (n+k)):ℝ) := by exact_mod_cast bound_pos _
    have q : (count v y U (n+k+1):ℝ) ≤
        (count v y U (n+k):ℝ) * bound (v * spin (n+k)) := by
      exact_mod_cast Products.refine_one v y U (n+k) _ (bound_valid _)
    rw [← Nat.add_assoc, Finset.sum_range_succ, mul_assoc v, ← spin_add, Real.exp_add,
      Real.exp_log p,← mul_assoc]
    exact q.trans (mul_le_mul_of_nonneg_right ih p.le)

theorem eventual {σ : ℝ} (p : exponent < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ),
    (count v y U (n+k):ℝ) ≤ count v y U n * ((125:ℝ)^σ)^k := by
  filter_upwards [QuarterSlices.Orbit.average p] with k h v y U n
  refine (multiply v y U n k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have g := Real.exp_le_exp.mpr (h (v * spin n))
  rwa [mul_comm σ,Real.exp_nat_mul,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 125)] at g

theorem elementary (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k) ≤ count v y U n * 13^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ,← mul_assoc]
    exact (Products.refine_one _ _ _ _ _ (Rows.cap _)).trans (Nat.mul_le_mul_right _ ih)

theorem uniform_growth {σ : ℝ} (p : exponent < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ),
    (count v y U (n+k):ℝ) ≤ C * count v y U n * ((125:ℝ)^σ)^k := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (eventual p)
  have c : (1:ℝ) ≤ 13^N := one_le_pow₀ (by norm_num)
  refine ⟨(13:ℝ)^N,c,?_⟩
  intro v y U n k
  have b : 1 ≤ (125:ℝ)^σ :=
    Real.one_le_rpow (by norm_num) (threshold.1.trans p).le
  have lo : 1 ≤ ((125:ℝ)^σ)^k := one_le_pow₀ b
  rcases le_total N k with l|l
  · refine (h k l v y U n).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) c) (by positivity)
  have z := (elementary v y U n k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (show 0 < 13 by decide) l))
  rw [mul_comm ((13:ℝ)^N)]
  exact (show (count v y U (n+k):ℝ) ≤ count v y U n * (13:ℝ)^N by exact_mod_cast z).trans
    (le_mul_of_one_le_right (by positivity) lo)

theorem cover {σ : ℝ} (p : exponent < σ) :
    ∃ C : ℝ, 1 ≤ C ∧
    (∀ (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ),
      count v y U n ≤ count v y U (n+k) ∧
      (count v y U (n+k):ℝ) ≤ C * count v y U n * ((125:ℝ)^σ)^k) ∧
    ∀ (v : Circle) (y : ℝ) (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R →
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ C * ((125:ℝ)^σ)^2 * (R/δ)^σ ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ := by
  obtain ⟨C,c,h⟩ := uniform_growth p
  exact ⟨C,c,fun v y U n k => ⟨Local.lower v y U n k,h v y U n k⟩,fun v y z _ _ =>
    Covers.from_growth (threshold.1.trans p) rfl (zero_lt_one.trans_le c) h v y z⟩

theorem content {σ : ℝ} (p : exponent < σ) (v : Circle) (y : ℝ) :
    hausdorffMeasure σ (slice v y) ≤ ENNReal.ofReal ((25:ℝ)^σ) := by
  have a := GPCountHausdorff.estimate v y univ (threshold.1.trans p).le
  rw [inter_univ] at a
  refine a.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [eventual p] with k h
  have q := h v y univ 0
  rw [zero_add] at q
  have g : (count v y univ k:ℝ) ≤ ((125:ℝ)^σ)^k :=
    q.trans (mul_le_of_le_one_left (by positivity) (by exact_mod_cast Growth.zero v y))
  rw [GPCountHausdorff.cost,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have z := Real.rpow_pos_of_pos (by norm_num : 0 < (125:ℝ)) σ
  calc
    _ ≤ (25:ℝ)^σ * (((125:ℝ)^σ)^k / ((125:ℝ)^σ)^k) := by gcongr
    _ = _ := by rw [div_self (by positivity),mul_one]

theorem dimension {σ : ℝ} (p : exponent < σ) (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal σ := by
  have t := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (content p v y)
  have m := dimH_le_of_hausdorffMeasure_ne_top (d := ⟨σ,(threshold.1.trans p).le⟩) t
  rw [← ENNReal.ofReal_coe_nnreal] at m
  exact m

theorem vanishes {σ : ℝ} (p : exponent < σ) (v : Circle) (y : ℝ) :
    hausdorffMeasure σ (slice v y) = 0 := by
  obtain ⟨τ,l,r⟩ := exists_between p
  apply hausdorffMeasure_of_dimH_lt (d := ⟨σ,(threshold.1.trans p).le⟩)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (dimension l v y).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (threshold.1.trans p)).mpr r)

end QuarterSlices.Estimates

import SliceOscillations.Visits.HighCounts

/-! The essential supremum is the exact upper boundary of positive
frequency exceedance levels on every family of linearly shifted blocks. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Threshold

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal Statistics HighCounts

def excess (t : ℝ) := max 0 (t - topLength)

theorem continuous : Continuous excess :=
  continuous_const.max (continuous_id.sub continuous_const)

theorem zero : Angles.value excess = 0 := by
  have h : (fun z => excess (Angles.phase z)) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ae_cap] with z a
    exact max_eq_left (sub_nonpos.mpr a)
  rw [Angles.value,ErgodicMean.mean,integral_congr_ae h,integral_zero,zero_div]

theorem majorant (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    (δ - topLength) * charge a δ k ≤ excess (a k) := by
  by_cases p : δ < a k
  · rw [charge,indicator_of_mem (show k ∈ {j | δ < a j} from p),mul_one]
    exact le_max_of_le_right (sub_le_sub_right p.le _)
  rw [charge,indicator_of_notMem (show k ∉ {j | δ < a j} from p),mul_zero]
  exact le_max_left _ _

theorem dominates (a : ℕ → ℝ) (δ : ℝ) (s n : ℕ) :
    (δ - topLength) * frequency a δ s n ≤ avg (fun i => excess (a (i+s))) n := by
  rw [frequency,avg,mul_left_comm,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => majorant a δ (i+s))) (by positivity)

theorem sparse {v : Circle} {a : ℕ → ℝ} (h : GrowingWindows.Law v a)
    {δ : ℝ} (p : topLength < δ) (A : ℕ) {ε : ℝ} (t : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ A*n, frequency a δ s n < ε := by
  let φ := fun z : Circle × (Fin 1 → ℝ) => excess (z.2 0)
  have b : Continuous φ := continuous.comp ((continuous_apply 0).comp continuous_snd)
  filter_upwards [h 1 φ b A _ (mul_pos (sub_pos.mpr p) t)] with n f s u
  have e := f (fun _ => 0) s (fun _ => u)
  have eq : WindowLaw.joint (fun _ => 0) φ = Angles.value excess := by
    simp only [WindowLaw.joint,φ,spin,pow_zero,mul_one]
    rfl
  rw [eq,zero,sub_zero] at e
  exact lt_of_mul_lt_mul_left ((dominates a δ s n).trans_lt (abs_lt.mp e).2) (sub_pos.mpr p).le

def frequent (a : ℕ → ℝ) (A : ℕ) :=
  {δ : ℝ | ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ s ≤ A*n, c < frequency a δ s n}

theorem exact_cap {v : Circle} {a : ℕ → ℝ} (h : GrowingWindows.Law v a) (A : ℕ) :
    IsLUB (frequent a A) topLength := by
  constructor
  · rintro δ ⟨c,p,t⟩
    by_contra! b
    obtain ⟨_,w,u⟩ := (t.and (sparse h b A p)).exists
    exact (w 0 (Nat.zero_le _)).not_ge (u 0 (Nat.zero_le _)).le
  intro x b
  by_contra! r
  obtain ⟨δ,f,g⟩ := exists_between r
  obtain ⟨c,p,t⟩ := HighCounts.all g
  exact f.not_ge (b (show δ ∈ frequent a A from ⟨c,p,t h A⟩))

end SliceOscillations.Visits.Threshold

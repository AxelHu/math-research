import EntropyIncrements.GaussProject
import EntropyIncrements.GaussShift
import EntropyIncrements.Heat.Curve
import EntropyIncrements.Chaos.Contraction
import EntropyIncrements.RealData

/-!
# Gaussian data from finite product laws

The scalar comparison is realized with one actual Gaussian channel for
each block. At correlation one the ordinary Cauchy inequality gives
monotonicity of the score norm. At smaller correlations we use the refined
comparison, with one common remainder in the variance budget.
-/

noncomputable section
open MeasureTheory Real Finset
namespace EntropyIncrements.Gauss
open Correlated

section Channel

variable {Ω : Type*} [Fintype Ω]

def channel (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    Profile (entropy w Y) where
  F := curve w Y
  M := fisher w Y
  derivative := curve_derivative w Y hw hs
  continuous := fisher_continuous w Y hw hs
  start := curve_start w Y hw hs
  finish := curve_finish w Y hw hs
  left := fisher_start w Y hw hs
  right := fisher_finish w Y hw hs
  unit t := ⟨fisher_pos w Y hw hs t, fisher_le_one w Y hw hs t⟩

/-- The noise-only residual orthogonal to the linear Gaussian mode. -/
def remainder (w Y : Ω → ℝ) (t : ℝ) : ℝ :=
  norm2 (residual (avg w (sample w Y t)))

theorem remainder_eval {w : Ω → ℝ} (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (Y : Ω → ℝ) (t : ℝ) :
    remainder w Y t = norm2 (avg w (sample w Y t)) - (fisher w Y t)^2 := by
  rw [remainder, norm2_residual (avg_mem w (sample_memLp w Y hw hs t)),
    sample_avg_mom hw hs, neg_sq]

theorem energy_sample (w Y : Ω → ℝ) (t : ℝ) :
    energy w (sample w Y t) = fisher w Y t := rfl

theorem fisher_projection {w A D Y : Ω → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (t : ℝ) : fisher w Y t ≤ fisher w A t := by
  let B : Pair := ⟨1, 0, zero_le_one, le_rfl, by norm_num⟩
  have h := joint_sq B hw (sample_memLp w A hw hs t) (sample_memLp w Y hw hs t)
  rw [score_joint B hw hs hi hy t t (one_mul _), energy_sample, energy_sample] at h
  exact le_of_mul_le_mul_right (by simpa only [B, one_mul, sq] using h)
    (fisher_pos w Y hw hs t)

end Channel

/-- A positive correlation with square q. -/
def correlatedPair (q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) : Pair where
  ρ := √q
  τ := √(1-q)
  left := sqrt_nonneg _
  right := sqrt_nonneg _
  unit := by rw [sq_sqrt hq.1.le, sq_sqrt (sub_nonneg.mpr hq.2), add_sub_cancel]

theorem shifted_time {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    (correlatedPair q hq).ρ * exp (t - log q / 2) = exp t := by
  have h : (correlatedPair q hq).ρ = exp (log q / 2) := by
    rw [exp_half, exp_log hq.1]
    rfl
  rw [h, ← exp_add, add_sub_cancel]

theorem contracts_pair (B : Pair) : Contracts B :=
  chaos_contraction B.ρ B.τ B.left B.right B.unit

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

def blockSum (X : ∀ i, Ω i → ℝ) (s : Finset I) (a : ∀ i, Ω i) :=
  ∑ i ∈ s, X i (a i)

omit [∀ i, Fintype (Ω i)] in
theorem blockSum_split (X : ∀ i, Ω i → ℝ) (s : Finset I) (a : ∀ i, Ω i) :
    blockSum X univ a = blockSum X s a + blockSum X sᶜ a :=
  (sum_add_sum_compl s (fun i => X i (a i))).symm

theorem blockSum_independent (hs : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → ℝ)
    (s : Finset I) : Independent (weight w) (blockSum X s) (blockSum X sᶜ) := by
  intro F
  rw [← weight_piecewise hs s (fun a => F (blockSum X s a) (blockSum X sᶜ a)), sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hl : blockSum X s (s.piecewise a b) = blockSum X s a := by
    refine sum_congr rfl fun i hi => ?_
    rw [piecewise_eq_of_mem _ _ _ hi]
  have hr : blockSum X sᶜ (s.piecewise a b) = blockSum X sᶜ b := by
    refine sum_congr rfl fun i hi => ?_
    rw [piecewise_eq_of_notMem _ _ _ (mem_compl.mp hi)]
  rw [hl, hr, mul_comm (weight w a), mul_assoc]

theorem blockSample_depends (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → ℝ) (s : Finset I)
    (r : ℝ) (a b : ∀ i, Ω i) (hab : ∀ i ∈ s, a i = b i) :
    sample (weight w) (blockSum X s) r a = sample (weight w) (blockSum X s) r b := by
  have he : blockSum X s a = blockSum X s b :=
    sum_congr rfl fun i hi => congrArg (X i) (hab i hi)
  funext x
  unfold sample
  rw [he]

theorem block_test (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (s : Finset I) (t q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    q * fisher (weight w) (blockSum X univ) t ^ 2 *
        (1 - fisher (weight w) (blockSum X s) (t - log q / 2)) ≤
      fisher (weight w) (blockSum X s) (t - log q / 2) *
        (projectedVar w s (sample (weight w) (blockSum X univ) t) +
          q^2 * remainder (weight w) (blockSum X univ) t) := by
  let r := t - log q / 2
  let B := correlatedPair q hq
  have hρ : B.ρ^2 = q := sq_sqrt hq.1.le
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have h := project_refined B (contracts_pair B) hw hs s
    (sample_memLp _ (blockSum X s) hw' hs' r)
    (sample_memLp _ (blockSum X univ) hw' hs' t)
    (sample_avg_mean hw' hs' _ t) (blockSample_depends w X s r)
  rw [score_joint B hw' hs' (blockSum_independent hs X s) (blockSum_split X s) r t
      (shifted_time hq t), energy_sample, sample_avg_mom hw' hs', neg_sq, mul_pow, hρ] at h
  unfold remainder
  dsimp only [r] at h
  linarith only [h]

variable {J : Type*} [Fintype J]

/-- No hypotheses on scores, entropy curves, or auxiliary projection data. -/
def productData (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (block : J → Finset I) (lam : J → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    RealData lam (entropy (weight w) (blockSum X univ))
      (fun j => entropy (weight w) (blockSum X (block j))) where
  full := channel _ _ (weight_pos hw) (weight_sum hs)
  part j := channel _ _ (weight_pos hw) (weight_sum hs)
  weight := hlam
  projection t j := fisher_projection (weight_pos hw) (weight_sum hs)
    (blockSum_independent hs X (block j)) (blockSum_split X (block j)) t
  η := remainder (weight w) (blockSum X univ)
  Q j t := projectedVar w (block j) (sample (weight w) (blockSum X univ) t)
  eta_nonneg _ := norm2_nonneg _
  Q_nonneg j _ := projectedVar_nonneg hw (block j) _
  budget t := by
    have hw' := weight_pos hw
    have hs' := weight_sum hs
    have h := projectedVar_packing hw hs block lam hlam hpack
      (sample_memLp _ (blockSum X univ) hw' hs' t)
    rw [energy_sample] at h
    rw [remainder_eval hw' hs']
    simp only [channel]
    linarith only [h]
  test t j q hq := block_test hw hs X (block j) t q hq

end EntropyIncrements.Gauss

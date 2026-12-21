import EntropyIncrements.GaussLinear

/-!
# Finite mixtures of pairs of noise functions

Each label has two functions of one Gaussian. Taking the mean over labels
does not average out the Gaussian variable. The centered energy and the
cross terms below record these two sources of variation separately.
-/

noncomputable section
open MeasureTheory Finset
namespace EntropyIncrements.Gauss.Correlated

variable {Ω : Type*} [Fintype Ω] {α : Type*}

/-- Average over the discrete labels at a fixed argument. -/
def avg (w : Ω → ℝ) (f : Ω → α → ℝ) (x : α) : ℝ := ∑ i, w i * f i x

theorem avg_int [MeasurableSpace α] {μ : Measure α} (w : Ω → ℝ) {f : Ω → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (avg w f) μ :=
  integrable_finset_sum _ (fun i _ => (hf i).const_mul (w i))

theorem integral_avg [MeasurableSpace α] {μ : Measure α} (w : Ω → ℝ) {f : Ω → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, avg w f x ∂μ) = ∑ i, w i * ∫ x, f i x ∂μ := by
  unfold avg
  rw [integral_finset_sum _ (fun i _ => (hf i).const_mul (w i))]
  simp only [integral_const_mul]

def energy (w : Ω → ℝ) (f : Ω → ℝ → ℝ) : ℝ := ∑ i, w i * norm2 (f i)

def joint (B : Pair) (w : Ω → ℝ) (f g : Ω → ℝ → ℝ) : ℝ :=
  ∑ i, w i * cross B (f i) (g i)

def centered (w : Ω → ℝ) (f : Ω → ℝ → ℝ) (i : Ω) (x : ℝ) := f i x - avg w f x

variable (w : Ω → ℝ) {f g : Ω → ℝ → ℝ}

theorem avg_mem (hf : ∀ i, MemLp (f i) 2 std) : MemLp (avg w f) 2 std :=
  memLp_finset_sum _ (fun i _ => (hf i).const_mul (w i))

theorem avg_mom (hf : ∀ i, MemLp (f i) 2 std) :
    mom (avg w f) = ∑ i, w i * mom (f i) := by
  have hi (i : Ω) : Integrable (fun x => f i x * x) std :=
    (hf i).integrable_mul std_mem
  simpa only [mom, avg, sum_mul, mul_assoc] using integral_avg w hi

theorem centered_mem (hf : ∀ i, MemLp (f i) 2 std) (i : Ω) :
    MemLp (centered w f i) 2 std :=
  (hf i).sub (avg_mem w hf)

theorem energy_int (hf : ∀ i, MemLp (f i) 2 std) :
    Integrable (fun x => ∑ i, w i * (f i x)^2) std :=
  avg_int w (fun i => (hf i).integrable_sq)

theorem integral_energy (hf : ∀ i, MemLp (f i) 2 std) :
    (∫ x, ∑ i, w i * (f i x)^2 ∂std) = energy w f :=
  integral_avg w (fun i => (hf i).integrable_sq)

theorem integral_joint (B : Pair) (hf : ∀ i, MemLp (f i) 2 std)
    (hg : ∀ i, MemLp (g i) 2 std) :
    (∫ z : ℝ × ℝ, ∑ i, w i * (f i z.1 * g i (B.ρ*z.1+B.τ*z.2)) ∂std.prod std) =
      joint B w f g :=
  integral_avg w (fun i => cross_int B (hf i) (hg i))

variable {w}

theorem energy_nonneg (hw : ∀ i, 0 < w i) (f : Ω → ℝ → ℝ) : 0 ≤ energy w f :=
  sum_nonneg fun i _ => mul_nonneg (hw i).le (norm2_nonneg _)

theorem joint_sq (B : Pair) (hw : ∀ i, 0 < w i) (hf : ∀ i, MemLp (f i) 2 std)
    (hg : ∀ i, MemLp (g i) 2 std) :
    joint B w f g ^ 2 ≤ energy w f * energy w g := by
  apply cs_sum (fun i => mul_nonneg (hw i).le (norm2_nonneg _))
    (fun i => mul_nonneg (hw i).le (norm2_nonneg _))
  intro i
  rw [mul_pow, mul_mul_mul_comm (w i), ← sq]
  exact mul_le_mul_of_nonneg_left (cross_sq B (hf i) (hg i)) (sq_nonneg _)

theorem energy_centered (hw1 : ∑ i, w i = 1) (hf : ∀ i, MemLp (f i) 2 std) :
    energy w (centered w f) = energy w f - norm2 (avg w f) := by
  rw [← integral_energy w (centered_mem w hf), ← integral_energy w hf, norm2,
    ← integral_sub (energy_int w hf) (avg_mem w hf).integrable_sq]
  apply integral_congr_ae
  filter_upwards with x
  calc
    _ = ∑ i, (w i * (f i x)^2 - 2 * (w i * f i x) * avg w f x + w i * (avg w f x)^2) := by
      refine sum_congr rfl fun i _ => ?_
      unfold centered
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_mul, hw1]
      unfold avg
      ring

/-- The projected family need only have the prescribed mean and the same
cross term against the test family. -/
theorem joint_centered (B : Pair) (hw1 : ∑ i, w i = 1)
    (hf : ∀ i, MemLp (f i) 2 std) (hg : ∀ i, MemLp (g i) 2 std) :
    joint B w (centered w f) (centered w g) =
      joint B w f g - cross B (avg w f) (avg w g) := by
  have hj : Integrable (fun z : ℝ × ℝ =>
      ∑ i, w i * (f i z.1 * g i (B.ρ*z.1+B.τ*z.2))) (std.prod std) :=
    avg_int w (fun i => cross_int B (hf i) (hg i))
  rw [← integral_joint w B (centered_mem w hf) (centered_mem w hg),
    ← integral_joint w B hf hg, cross,
    ← integral_sub hj (cross_int B (avg_mem w hf) (avg_mem w hg))]
  apply integral_congr_ae
  filter_upwards with z
  let x := z.1
  let y := B.ρ*z.1+B.τ*z.2
  calc
    _ = ∑ i, (w i * (f i x * g i y) - (w i * f i x) * avg w g y -
        avg w f x * (w i * g i y) + w i * (avg w f x * avg w g y)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold centered
      dsimp only [x, y]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul,
        ← mul_sum, ← sum_mul, hw1]
      dsimp only [avg, x, y]
      ring

theorem joint_refined (B : Pair) (hB : Contracts B) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hf : ∀ i, MemLp (f i) 2 std) (hg : ∀ i, MemLp (g i) 2 std)
    (h0 : (∫ x, avg w g x ∂std) = 0) :
    joint B w f g ^ 2 ≤ energy w f * (energy w (centered w g) +
      ((B.ρ^2)^2 * norm2 (residual (avg w g)) + B.ρ^2 * mom (avg w g) ^ 2)) := by
  have ha := joint_sq B hw (centered_mem w hf) (centered_mem w hg)
  have hb := cross_sq_refined B hB (avg_mem w hf) (avg_mem w hg) h0
  have hc := cs_add (energy_nonneg hw _) (energy_nonneg hw _) (norm2_nonneg _)
    (add_nonneg (mul_nonneg (sq_nonneg _) (norm2_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ha hb
  rwa [joint_centered B hw1 hf hg, energy_centered hw1 hf,
    sub_add_cancel, sub_add_cancel] at hc

end EntropyIncrements.Gauss.Correlated

import EntropyIncrements.GaussAverage
import EntropyIncrements.Heat.Projection

/-!
# Testing a partial observation against the score of the sum

Freeze the complementary signal and the second noise. At a matching
time shift, the full score is a function of the partial observation.
The resulting identity holds after unfreezing, with no differentiability
in the correlation parameter required.
-/

noncomputable section
open MeasureTheory Real Finset
namespace EntropyIncrements.Gauss.Correlated

variable {Ω : Type*} [Fintype Ω]

def Independent (w A D : Ω → ℝ) : Prop :=
  ∀ F : ℝ → ℝ → ℝ, (∑ i, w i * F (A i) (D i)) =
    ∑ j, w j * ∑ i, w i * F (A i) (D j)

theorem joint_slice (B : Pair) (w : Ω → ℝ) {f g : Ω → ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 std) (hg : ∀ i, MemLp (g i) 2 std) :
    joint B w f g = ∫ e, ∑ i, w i *
      ∫ b, g i (B.ρ*b+B.τ*e) * f i b ∂std ∂std := by
  have hi (i : Ω) : Integrable
      (fun e => ∫ b, g i (B.ρ*b+B.τ*e) * f i b ∂std) std := by
    simp_rw [mul_comm _ (f i _)]
    exact (cross_int B (hf i) (hg i)).integral_prod_right
  refine Eq.trans ?_ (integral_avg w hi).symm
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  simp_rw [mul_comm _ (f i _)]
  exact integral_prod_symm _ (cross_int B (hf i) (hg i))

variable {w A Y D : Ω → ℝ}

theorem score_affine (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (Y : Ω → ℝ) (t a b : ℝ) : MemLp (fun x => score w Y t (a*x+b)) 2 std := by
  obtain ⟨i⟩ := alphabet_nonempty w hs
  have hc : Continuous (fun x => score w Y t (a*x+b)) :=
    (score_continuous w Y hw hs t).comp (by fun_prop)
  have hm : MemLp (fun x => a*x+b-exp t*Y i) 2 std :=
    ((std_mem.const_mul a).add (memLp_const b)).sub (memLp_const _)
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine (hm.integrable_sq.add (integrable_const (2 / w i))).mono'
    (hc.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sample, sub_add_cancel, Pi.add_apply] using
    sample_sq_le w Y hw hs t i (a*x+b-exp t*Y i)

private theorem frozen_test (B : Pair) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (A Y : Ω → ℝ) (r t : ℝ) (hr : B.ρ * exp r = exp t) (e d : ℝ) :
    (∑ i, w i * ∫ b, score w Y t (B.ρ*b+B.τ*e+exp t*(A i+d)) *
       score w A r (b+exp r*A i) ∂std) =
    -∑ i, w i * ∫ b, score w Y t (B.ρ*b+B.τ*e+exp t*(A i+d)) * b ∂std := by
  let φ := fun v => score w Y t (B.ρ*v+B.τ*e+exp t*d)
  have he (i : Ω) (b : ℝ) : φ (b+exp r*A i) =
      score w Y t (B.ρ*b+B.τ*e+exp t*(A i+d)) := by
    unfold φ
    congr 1
    rw [mul_add, ← mul_assoc, hr]
    ring
  have hm (i : Ω) : MemLp (fun b => φ (b+exp r*A i)) 2 std := by
    simp_rw [he, add_assoc (B.ρ*_)]
    exact score_affine hw hs Y t B.ρ (B.τ*e+exp t*(A i+d))
  simpa only [he, sample] using score_projection_of_memLp w A hw hs r φ hm

theorem slice_projection (B : Pair) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (r t : ℝ) (hr : B.ρ * exp r = exp t) (e : ℝ) :
    (∑ i, w i * ∫ b, sample w Y t i (B.ρ*b+B.τ*e) * sample w A r i b ∂std) =
    -∑ i, w i * ∫ b, sample w Y t i (B.ρ*b+B.τ*e) * b ∂std := by
  let L := fun u d => ∫ b, score w Y t (B.ρ*b+B.τ*e+exp t*(u+d)) *
    score w A r (b+exp r*u) ∂std
  let R := fun u d => ∫ b, score w Y t (B.ρ*b+B.τ*e+exp t*(u+d)) * b ∂std
  have h : (∑ i, w i * L (A i) (D i)) = -∑ i, w i * R (A i) (D i) := by
    rw [hi L, hi R, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_neg]
    exact congrArg (w j * ·) (frozen_test B hw hs A Y r t hr e (D j))
  simpa only [L, R, sample, hy] using h

theorem score_joint (B : Pair) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (r t : ℝ) (hr : B.ρ * exp r = exp t) :
    joint B w (sample w A r) (sample w Y t) = B.ρ * fisher w Y t := by
  have hg := sample_memLp w Y hw hs t
  have he : joint B w (sample w A r) (sample w Y t) =
      -joint B w (fun _ x => x) (sample w Y t) := by
    rw [joint_slice B w (sample_memLp w A hw hs r) hg,
      joint_slice B w (fun _ => std_mem) hg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with e
    exact slice_projection B hw hs hi hy r t hr e
  rw [he, ← neg_neg (B.ρ * fisher w Y t), ← mul_neg, ← sample_mul_noise w Y hw hs t]
  unfold joint
  rw [mul_sum]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  rw [id_cross B (hg i), mul_left_comm]
  rfl

theorem sample_avg_mean (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (Y : Ω → ℝ) (t : ℝ) :
    (∫ x, avg w (sample w Y t) x ∂std) = 0 := by
  rw [integral_avg _ (fun i => (sample_memLp w Y hw hs t i).integrable (by norm_num))]
  exact sample_mean w Y hw hs t

theorem sample_avg_mom (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (Y : Ω → ℝ) (t : ℝ) :
    mom (avg w (sample w Y t)) = -fisher w Y t := by
  rw [avg_mom _ (sample_memLp w Y hw hs t)]
  exact sample_mul_noise w Y hw hs t

end EntropyIncrements.Gauss.Correlated

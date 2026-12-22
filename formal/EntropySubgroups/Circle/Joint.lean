import EntropySubgroups.Circle.Projection

/-! Correlated circular observations of a summand and of the whole sum. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Correlated
variable {Ω : Type*} [Fintype Ω] {w A Y D : Ω → ℝ}

theorem circle_slice (B : Pair) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (r t : ℝ) (hr : B.ρ * exp r = exp t) (e : ℝ) :
    (∑ i, w i * ∫ b, signalScore w Y t i (B.ρ*b+B.τ*e) * signalScore w A r i b ∂std) =
    -∑ i, w i * ∫ b, signalScore w Y t i (B.ρ*b+B.τ*e) * b ∂std := by
  let F := fun d x => c w Y t (x + (d + exp (-t)*(B.τ*e)))
  have hc (d : ℝ) : Continuous (F d) :=
    (c_continuous w Y hw hs t).comp (continuous_id.add continuous_const)
  have hp (d : ℝ) : Function.Periodic (F d) 1 := by
    intro x
    unfold F
    rw [add_right_comm x 1]
    exact c_periodic w Y t _
  have hρ : exp (-t) * B.ρ = exp (-r) := by
    apply mul_right_cancel₀ (exp_pos r).ne'
    rw [mul_assoc, hr, ← exp_add, ← exp_add, neg_add_cancel, neg_add_cancel]
  have he (x d b : ℝ) :
      F d (obs r x b) = c w Y t (obs t (x+d) (B.ρ*b+B.τ*e)) := by
    unfold F obs
    congr 1
    rw [← hρ]
    ring
  let L := fun u d => ∫ b, F d (obs r u b) * c w A r (obs r u b) ∂std
  let R := fun u d => ∫ b, F d (obs r u b) * b ∂std
  have h : (∑ i, w i * L (A i) (D i)) = -∑ i, w i * R (A i) (D i) := by
    rw [hi L, hi R, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_neg]
    exact congrArg (w j * ·) (projected w A hw hs (hc (D j)) (hp (D j)) r)
  simpa only [L, R, he, signalScore, hy] using h

theorem circle_joint (B : Pair) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (r t : ℝ) (hr : B.ρ * exp r = exp t) :
    joint B w (signalScore w A r) (signalScore w Y t) = B.ρ * J w Y t := by
  have hg := signal_mem w Y hw hs t
  have he : joint B w (signalScore w A r) (signalScore w Y t) =
      -joint B w (fun _ x => x) (signalScore w Y t) := by
    rw [joint_slice B w (signal_mem w A hw hs r) hg,
      joint_slice B w (fun _ => std_mem) hg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with e
    exact circle_slice B hw hs hi hy r t hr e
  rw [he, ← neg_neg (B.ρ * J w Y t), ← mul_neg, ← score_noise w Y hw hs t]
  unfold joint
  rw [mul_sum]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  rw [id_cross B (hg i), mul_left_comm]
  rfl

theorem J_mono (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hi : Independent w A D) (hy : ∀ i, Y i = A i + D i)
    (t : ℝ) : J w Y t ≤ J w A t := by
  let B : Pair := ⟨1, 0, zero_le_one, le_rfl, by norm_num⟩
  have h := joint_sq B hw (signal_mem w A hw hs t) (signal_mem w Y hw hs t)
  rw [circle_joint B hw hs hi hy t t (one_mul _), signal_energy w Y hw hs,
    signal_energy w A hw hs] at h
  rcases (J_unit w Y hw hs t).1.eq_or_lt with hz | hp
  · rw [← hz]
    exact (J_unit w A hw hs t).1
  · exact le_of_mul_le_mul_right (by simpa only [B, one_mul, sq] using h) hp

end EntropySubgroups.Circle

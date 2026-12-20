import SpectralSampling.Variance
import SpectralSampling.Activity

/-!
# One list of observation times and letters for every target component

The phase in `readout` already includes conjugation.  The estimate
is of the increment over the previous predictor, so the target is the
actual coefficient minus its previous conditional mean.
-/

namespace SpectralSampling
noncomputable section

variable {T Ω : Type*} [Fintype T] [Fintype Ω] {m : ℕ}
  (p : Law T) (phase : Fin m → T → ℂ)

def bias (g : T → ℂ) (target : Fin m → ℂ) : ℝ :=
  ∑ i, ‖p.cavg (fun t => phase i t * g t) - target i‖ ^ 2

def rowLoss (g : T → ℂ) (h : ∀ t, ‖g t‖ ≤ 2) (target : Fin m → ℂ) : ℝ :=
  ((trial p g h).copies (512*m)).avg (fun x =>
    ∑ i, ‖Law.sampleMean (512*m) (readout (phase i)) x - target i‖ ^ 2)

theorem row_loss_le (hm : 0 < m) (hu : ∀ i t, ‖phase i t‖ = 1)
    (g : T → ℂ) (h : ∀ t, ‖g t‖ ≤ 2) (target : Fin m → ℂ) :
    rowLoss p phase g h target ≤
      (1/64) * p.avg (fun t => ‖g t‖) + bias p phase g target := by
  have hn : 0 < 512*m := by omega
  let v := trial p g h
  unfold rowLoss
  rw [Law.avg_sum]
  calc
    _ ≤ ∑ i, (8 * p.avg (fun t => ‖g t‖) / ((512*m : ℕ) : ℝ) +
          ‖p.cavg (fun t => phase i t * g t) - target i‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply (v.sampleMean_error hn (readout (phase i)) (target i)).trans
      unfold v
      rw [trial_mean]
      exact add_le_add_left (div_le_div_of_nonneg_right
        (trial_second p g (phase i) h (hu i)) (by positivity)) _
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, bias]
      congr 1
      push_cast
      field_simp
      ring

/-- The marginal distribution of the encoded letter, mixing sample rows and times. -/
def outputLaw (q : Law Ω) (g : Ω → T → ℂ) (h : ∀ x t, ‖g x t‖ ≤ 2) :
    Law (Fin 5) where
  weight i := q.avg (fun x => p.avg (fun t => (rounded (g x t) (h x t)).weight i))
  nonneg i := q.avg_nonneg (fun x =>
    p.avg_nonneg (fun t => (rounded (g x t) (h x t)).nonneg i))
  total := by
    rw [← Law.avg_sum]
    simp only [← Law.avg_sum, Law.total, Law.avg_const]

theorem output_activity (q : Law Ω) (g : Ω → T → ℂ) (h : ∀ x t, ‖g x t‖ ≤ 2) :
    1 - (outputLaw p q g h).weight 0 ≤
      (1/2) * q.avg (fun x => p.avg (fun t => ‖g x t‖)) := by
  have he : (outputLaw p q g h).weight 0 =
      1 - q.avg (fun x => p.avg (fun t => active (g x t))) := by
    change q.avg (fun x => p.avg (fun t => 1 - active (g x t))) = _
    simp only [Law.avg_sub, Law.avg_const]
  rw [he, sub_sub_cancel, ← Law.avg_mul]
  apply q.avg_le
  intro x
  rw [← Law.avg_mul]
  apply p.avg_le
  intro t
  linarith [active_le (g x t)]

/-- A finite stage with explicit slack for both Cesàro limits. -/
theorem shared_sampling (hm : 0 < m) (hu : ∀ i t, ‖phase i t‖ = 1)
    (q : Law Ω) (g : Ω → T → ℂ) (h : ∀ x t, ‖g x t‖ ≤ 2)
    (target : Ω → Fin m → ℂ) {D : ℝ} (hD : D ∈ Set.Icc (0 : ℝ) 1)
    (hmass : q.avg (fun x => p.avg (fun t => ‖g x t‖)) ≤ 6*D)
    (hbias : q.avg (fun x => bias p phase (g x) (target x)) ≤ D/32) :
    q.avg (fun x => rowLoss p phase (g x) (h x) (target x)) ≤ D/8 ∧
    (512*(m:ℝ)) * (outputLaw p q g h).entropy ≤ 2048*(m:ℝ)*phi D := by
  constructor
  · have hs := q.avg_le (fun x => row_loss_le p phase hm hu (g x) (h x) (target x))
    rw [Law.avg_add, Law.avg_mul] at hs
    linarith
  · have ha := output_activity p q g h
    have hs := (outputLaw p q g h).five_entropy hD (by linarith [hD.1])
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ) by positivity)]

end
end SpectralSampling

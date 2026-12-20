import SpectralSampling.Budget
import SpectralSampling.Sampler

/-!
# From a sequence of finite experiments to the block inequality

The time box can depend on the stage.  The analytic hypotheses are an
upper bound on the mean prediction error, a squared bias budget and
the comparison with the updated record and the terminal decoding cost.
-/

namespace SpectralSampling
noncomputable section

structure Experiment (m : ℕ) where
  timeCount : ℕ
  rowCount : ℕ
  p : Law (Fin timeCount)
  q : Law (Fin rowCount)
  g : Fin rowCount → Fin timeCount → ℂ
  phase : Fin m → Fin timeCount → ℂ
  target : Fin rowCount → Fin m → ℂ
  bound : ∀ x t, ‖g x t‖ ≤ 2
  unit : ∀ i t, ‖phase i t‖ = 1

namespace Experiment

variable {m : ℕ} (s : Experiment m)

def risk : ℝ :=
  s.q.avg (fun x => rowLoss s.p s.phase (s.g x) (s.bound x) (s.target x))

def cost : ℝ :=
  (512*(m:ℝ)) * (outputLaw s.p s.q s.g s.bound).entropy

def firstMoment : ℝ := s.q.avg (fun x => s.p.avg (fun t => ‖s.g x t‖))

def squaredBias : ℝ := s.q.avg (fun x => bias s.p s.phase (s.g x) (s.target x))

theorem stage (hm : 0 < m) {D : ℝ} (hD : D ∈ Set.Icc (0 : ℝ) 1)
    (hfirst : s.firstMoment ≤ 6*D) (hbias : s.squaredBias ≤ D/32) :
    s.risk ≤ D/8 ∧ s.cost ≤ 2048 * (m:ℝ) * phi D :=
  shared_sampling s.p s.phase hm s.unit s.q s.g s.bound s.target hD hfirst hbias

end Experiment

theorem sampling_to_blocks {err loss paid : ℕ → ℝ} (s : ∀ j, Experiment (2^j))
    {n : ℕ} (hn : 0 < n) {H : ℝ}
    (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1) (ha : Antitone err)
    (hl : ∀ j, loss j ∈ Set.Icc (0 : ℝ) 1) (hp : paid 0 = 0)
    (hfirst : ∀ j, (s j).firstMoment ≤ 6*loss j)
    (hbias : ∀ j, (s j).squaredBias ≤ loss j/32)
    (hupdate : ∀ j, loss (j+1) ≤ err (2^j) + (s j).risk)
    (hcost : ∀ j, paid (j+1) ≤ paid j + (s j).cost)
    (hdecode : ∀ j, H ≤ paid j + 4 + 16*n*phi (loss j)) :
    H ≤ 65536*(1 + charge err n) := by
  have ht (j : ℕ) := (s j).stage (by positivity) (hl j) (hfirst j) (hbias j)
  refine block_bound hn he ha hl hp ?_ ?_ hdecode
  · intro j
    exact (hupdate j).trans (add_le_add_right (ht j).1 _)
  · intro j
    have h := (ht j).2
    push_cast at h
    exact (hcost j).trans (add_le_add_right h _)

end
end SpectralSampling

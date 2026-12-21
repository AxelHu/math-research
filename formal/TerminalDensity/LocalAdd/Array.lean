import TerminalDensity.LocalAdd.ArrayBound

/-! From finite reflection arrays to the weak local addition hypothesis. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {N : ℕ → ℕ} {p i : ℕ} {α E : ℕ → ℕ → ℝ} {R : ℕ → ℕ → ℕ} {ε : ℝ}

/-- The scale may follow an arbitrary subsequence. The threshold is fixed while
the two normalized finite error terms tend to zero. -/
theorem array_losses_tendsto (hN : Tendsto N atTop atTop) (he : 0 < ε)
    (hE : ∀ n u, E n u ∈ Icc (0 : ℝ) 1)
    (herr : Tendsto (fun n => arrayError (N n) p (α n) (R n) (E n) / (N n : ℝ)^2)
      atTop (𝓝 0))
    (htv : Tendsto (fun n => arrayTV (N n) (α n) / (N n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => losses (arrayIn (N n) i ε (α n)) (arrayOut (N n) p i (R n))
      (arrayActive (N n) (E n))) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hedge : Tendsto (fun n => 4 / (N n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hupper := hedge.add ((herr.add (htv.const_mul 2)).div_const ε)
  simp only [mul_zero, add_zero, zero_div] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n => array_losses_nn (hE n)) ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact array_losses_le hn he (hE n)

/-- Package convergent primitives into a certificate for the fixed threshold.
Only the two discrete error rates, not triangle integrals, are inputs. -/
def arrayApproximation {A B m : ℝ → ℝ} (hN : Tendsto N atTop atTop) (he : 0 < ε)
    (hE : ∀ n u, E n u ∈ Icc (0 : ℝ) 1)
    (herr : Tendsto (fun n => arrayError (N n) p (α n) (R n) (E n) / (N n : ℝ)^2)
      atTop (𝓝 0))
    (htv : Tendsto (fun n => arrayTV (N n) (α n) / (N n : ℝ)) atTop (𝓝 0))
    (hA : ∀ x ∈ Icc (0 : ℝ) 2,
      Tendsto (fun n => prim (arrayIn (N n) i ε (α n)) x) atTop (𝓝 (prim A x)))
    (hB : ∀ x ∈ Icc (0 : ℝ) 2,
      Tendsto (fun n => prim (arrayOut (N n) p i (R n)) x) atTop (𝓝 (prim B x)))
    (hm : ∀ x ∈ Icc (0 : ℝ) 2,
      Tendsto (fun n => prim (arrayActive (N n) (E n)) x) atTop (𝓝 (prim m x))) :
    Approximation A B m where
  incoming n := arrayIn (N n) i ε (α n)
  outgoing n := arrayOut (N n) p i (R n)
  centers n := arrayActive (N n) (E n)
  inputs n := arrayIn_profile (N n) i ε (α n)
  outputs n := arrayOut_profile (N n) p i (R n)
  active n := arrayActive_profile (N n) (hE n)
  inc := hA
  out := hB
  ctr := hm
  vanish := array_losses_tendsto hN he hE herr htv

end TerminalDensity.LocalAdd

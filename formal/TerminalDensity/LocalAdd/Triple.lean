import TerminalDensity.LocalAdd.Base

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q T : ℝ → ℝ}

theorem triple_int (hp : Integrable P) (hq : Integrable Q) (hr : Profile T) :
    Integrable (fun z : ℝ × ℝ => P z.1 * Q z.2 * T (z.1+z.2)) (volume.prod volume) := by
  exact (hp.mul_prod hq).mul_bdd (hr.meas.comp
    (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (by exact ae_of_all _ fun z => hr.bound (z.1+z.2))

theorem triple_int_row (F : ℝ → ℝ) (hq : Integrable Q) (hr : Profile T) (x : ℝ) :
    Integrable (fun y => F x * Q y * T (x+y)) := by
  exact (hq.const_mul (F x)).mul_bdd (hr.meas.comp
    (measurable_const.add measurable_id)).aestronglyMeasurable
      (by exact ae_of_all _ fun y => hr.bound (x+y))

theorem triple_swap (hp : Integrable P) (hq : Integrable Q) (hr : Profile T) :
    triple P Q T = triple Q P T := by
  unfold triple
  rw [integral_integral_swap (triple_int hp hq hr)]
  congr 1
  ext y
  congr 1
  ext x
  rw [add_comm, mul_comm (P x)]

theorem triple_nn (hp : Band P) (hq : Band Q) (hr : Profile T) :
    0 ≤ triple P Q T := by
  exact integral_nonneg fun x => integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hp.nn x) (hq.nn y)) (hr.nn _)

end TerminalDensity.LocalAdd

import PriorityCosts.Centers

/-! Small radical identities and the exact defect of the triple equation. -/

noncomputable section
namespace PriorityCosts
open Finset Real

theorem four : √4 = (2:ℝ) := by
  rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem nine_root : √9 = (3:ℝ) := by
  rw [show (9 : ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]

set_option maxHeartbeats 900000 in
theorem eight_radical :
    rho 8 3 = 8 - 84*√2 + 336*√3 - 700*2 + 840*√5 - 588*√6 + 224*√7 - 36*√8 := by
  norm_num [rho,mass,raw,row,sum_range_succ,Nat.choose,four]
  ring

set_option maxHeartbeats 900000 in
theorem triple_radical :
    rho 9 3 = 9 - 108*√2 + 504*√3 - 1260*2 + 1890*√5 - 1764*√6
      + 1008*√7 - 324*√8 + 45*3 := by
  norm_num [rho,mass,raw,row,sum_range_succ,Nat.choose,four,nine_root]
  ring

set_option maxHeartbeats 1200000 in
theorem six_radical :
    rho 9 6 = -9 + 216*√2 - 1764*√3 + 7056*2 - 15876*√5 + 21168*√6
      - 16632*√7 + 7128*√8 - 1287*3 := by
  norm_num [rho,mass,raw,row,sum_range_succ,Nat.choose,four,nine_root]
  ring

theorem raw_step : raw 9 3 - raw 9 2 =
    -84*√3 + 504*2 - 1260*√5 + 1680*√6 - 1260*√7 + 504*√8 - 84*3 := by
  norm_num [raw,row,sum_range_succ,Nat.choose,four,nine_root]
  ring

def alternatingRoot : ℝ := √3 - 6*2 + 15*√5 - 20*√6 + 15*√7 - 6*√8 + 3

theorem defect : alternatingRoot + m3 - m6 = eta := by
  unfold alternatingRoot eta
  linarith only [delta_formula,raw_step]

end PriorityCosts

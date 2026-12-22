import EntropySlopes.Gaussian.Fibre

/-!
# Pointwise sandwich of a one-dimensional Gaussian mixture

Within a common cell we use the mass of that cell. In the other
direction we allow all cells, with an exponential penalty in distance.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss MeasureTheory

namespace Lattice

variable {Ω : Type*} [Fintype Ω]

def Resolves (Y : Ω → ℝ) (K : Ω → ℤ) (t : ℝ) : Prop :=
  ∀ i j, abs (|(K j : ℝ) - K i| - |exp t * Y i - exp t * Y j|) ≤ 1

private theorem local_bell {a b : ℝ} (h : |a-b| ≤ 1) (g : ℝ) :
    bell g * exp (-(g^2+1)) ≤ bell (g + a - b) := by
  unfold bell
  rw [← Real.exp_add,Real.exp_le_exp]
  have h' : (a-b)^2 ≤ 1 := by
    nlinarith [sq_abs (a-b),abs_nonneg (a-b)]
  nlinarith only [h',sq_nonneg (g-(a-b)),sq_nonneg g]

private theorem far_bell {a b : ℝ} {j k : ℤ} (h : |(j : ℝ)-k| - |a-b| ≤ 1) (g : ℝ) :
    bell (g+a-b) ≤ kernel j k * (bell g * exp (g^2+2)) := by
  have hu : |a-b| ≤ |g+a-b| + |g| := by
    convert abs_sub (g+a-b) g using 2
    ring
  have aux (y : ℝ) : 2*|y| ≤ y^2 + 1 := by
    nlinarith only [sq_nonneg (|y|-1),sq_abs y]
  unfold bell kernel
  rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hu,h,aux (g+a-b),aux g]

variable {w Y : Ω → ℝ} {K : Ω → ℤ} {t : ℝ}
  (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hr : Resolves Y K t)

include hw hr in
theorem lower_mix (i : Ω) (g : ℝ) :
    mass w K (K i) * (bell g * exp (-(g^2+1))) ≤ mix w Y t (g + exp t * Y i) := by
  unfold mass mix
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => K j = K i) univ)
    (fun j _ _ => mul_nonneg (hw j).le (bell_pos _).le))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (local_bell ?_ g) (hw j).le
  have h := (abs_le.mp (hr i j)).1
  rw [(mem_filter.mp hj).2,sub_self,abs_zero] at h
  linarith

include hw hr in
theorem upper_mix (i : Ω) (g : ℝ) :
    mix w Y t (g + exp t * Y i) ≤ envelope w K (K i) * (bell g * exp (g^2+2)) := by
  unfold mix envelope
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (far_bell (abs_le.mp (hr i j)).2 g) (hw j).le

include hw hs hr in
theorem info_above (i : Ω) (g : ℝ) :
    info w Y i t g ≤ g^2 + (1-log (mass w K (K i))) := by
  have hm := mass_pos hw K i
  have hb := bell_pos g
  have hh := Real.log_le_log (mul_pos hm (mul_pos hb (exp_pos _))) (lower_mix hw hr i g)
  rw [log_mul hm.ne' (by positivity), log_mul hb.ne' (exp_pos _).ne', log_exp] at hh
  unfold info
  rw [log_div hb.ne' (mix_pos w Y hw hs _ _).ne']
  linarith only [hh]

include hw hs hr in
theorem info_below (i : Ω) (g : ℝ) :
    -(g^2+(2+log (envelope w K (K i)))) ≤ info w Y i t g := by
  have hm := envelope_pos hw K i
  have hb := bell_pos g
  have hh := Real.log_le_log (mix_pos w Y hw hs _ _) (upper_mix hw hr i g)
  rw [log_mul hm.ne' (by positivity), log_mul hb.ne' (exp_pos _).ne', log_exp] at hh
  unfold info
  rw [log_div hb.ne' (mix_pos w Y hw hs _ _).ne']
  linarith only [hh]

end Lattice
end EntropySlopes.Gaussian

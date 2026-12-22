import EntropySubgroups.Information.Variational

/-!
# Projection and additional independent noise

The variational formula permits a test on a projected output to be
pulled back to the original group. A test on an output with additional
independent noise can be pulled back for each fixed noise label and
then averaged. Neither operation requires a finite ambient group.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

open Information

variable {Ω Ξ Λ G B : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Λ]
variable [AddCommGroup G] [AddCommGroup B]

section Two

variable (w : Ω → ℝ) (v : Ξ → ℝ) (Y : Ω → G) (W : Ξ → G)

theorem gain_swap :
    gain w v Y W + discreteEntropy v W = gain v w W Y + discreteEntropy w Y := by
  classical
  simp only [gain, sub_add_cancel, discreteEntropy]
  refine Fintype.sum_equiv (Equiv.prodComm Ω Ξ) _ _ fun a => ?_
  change w a.1 * v a.2 * _ = v a.2 * w a.1 * _
  rw [mul_comm (v a.2) (w a.1)]
  congr 3
  unfold discreteAtom
  refine Fintype.sum_equiv (Equiv.prodComm Ω Ξ) _ _ fun b => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    add_comm (W b.2) (Y b.1), add_comm (W a.2) (Y a.1), mul_comm (v b.2) (w b.1)]

variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 < v j) (ht : ∑ j, v j = 1)
include hw hs hv ht

theorem gain_nonneg : 0 ≤ gain w v Y W := by
  have h := gain_test w v Y W hw hs hv ht (fun _ _ => 1) 1 zero_lt_one
    (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one) (fun _ => by simp [hs])
  simpa only [log_one, mul_zero, sum_const_zero, add_zero] using h

theorem gain_map_le (proj : G →+ B) :
    gain w v (proj ∘ Y) (proj ∘ W) ≤ gain w v Y W := by
  let F := ratio w v (proj ∘ Y) (proj ∘ W)
  have hp (i : Ω) (j : Ξ) : 0 < F i (proj (Y i + W j)) := by
    rw [map_add]
    exact ratio_pos w v (proj ∘ Y) (proj ∘ W) hw hv i j
  have h := gain_test w v Y W hw hs hv ht (fun i x => F i (proj x)) 1 zero_lt_one
    (fun i x => ratio_nonneg w v (proj ∘ Y) (proj ∘ W) hw hv i (proj x)) hp
    (fun x => ratio_sum_le w v (proj ∘ Y) (proj ∘ W) (proj x))
  rw [gain_eq_ratio w v (proj ∘ Y) (proj ∘ W) hw hs hv]
  simpa only [F, Function.comp_apply, map_add, log_one, add_zero] using h

theorem entropy_project_le_gain (proj : G →+ B) :
    discreteEntropy w (proj ∘ Y) ≤ gain w v Y W + discreteEntropy v (proj ∘ W) := by
  have hn := gain_nonneg v w (proj ∘ W) (proj ∘ Y) hv ht hw hs
  have he := gain_swap w v (proj ∘ Y) (proj ∘ W)
  have hu := gain_map_le w v Y W hw hs hv ht proj
  linarith only [hn, he, hu]

end Two

/-- Adding an independent variable to the base can only decrease the gain. -/
theorem gain_add_le (w : Ω → ℝ) (v : Ξ → ℝ) (u : Λ → ℝ)
    (Y : Ω → G) (W : Ξ → G) (Z : Λ → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hv : ∀ j, 0 < v j) (ht : ∑ j, v j = 1)
    (hu : ∀ k, 0 < u k) (hu1 : ∑ k, u k = 1) :
    gain w (fun a : Ξ × Λ => v a.1 * u a.2) Y (fun a => W a.1 + Z a.2) ≤ gain w v Y W := by
  let P := fun a : Ξ × Λ => v a.1 * u a.2
  let Q := fun a : Ξ × Λ => W a.1 + Z a.2
  let F := ratio w P Y Q
  have hP (a : Ξ × Λ) : 0 < P a := mul_pos (hv _) (hu _)
  have h (k : Λ) :
      (∑ i, w i * ∑ j, v j * log (F i (Y i + W j + Z k))) ≤ gain w v Y W := by
    have hp (i : Ω) (j : Ξ) : 0 < F i (Y i + W j + Z k) := by
      rw [add_assoc]
      exact ratio_pos w P Y Q hw hP i (j, k)
    have he := gain_test w v Y W hw hs hv ht (fun i x => F i (x + Z k)) 1 zero_lt_one
      (fun i x => ratio_nonneg w P Y Q hw hP i (x + Z k)) hp
      (fun x => ratio_sum_le w P Y Q (x + Z k))
    simpa only [log_one, add_zero] using he
  change gain w P Y Q ≤ _
  rw [gain_eq_ratio w P Y Q hw hs hP]
  calc
    _ = ∑ k, u k * ∑ i, w i * ∑ j, v j * log (F i (Y i + W j + Z k)) := by
      change (∑ i, w i * ∑ a, P a * log (F i (Y i + Q a))) = _
      simp only [Fintype.sum_prod_type, P, Q, mul_sum, add_assoc]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ k, u k * gain w v Y W := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (h k) (hu k).le
    _ = _ := by rw [← sum_mul, hu1, one_mul]

end EntropySubgroups

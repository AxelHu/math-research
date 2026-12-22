import EntropySubgroups.Information.Basic

/-!
# A finite variational formula for entropy gain

An input-dependent test is evaluated at the actual sum. Its cost is
measured against an independent copy of the sum. The exact likelihood
ratio attains the bound. On a sum outside the support we may set that
ratio to zero, so no full-support condition on the group is needed.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {Ω Ξ G : Type*} [Fintype Ω] [Fintype Ξ] [AddCommGroup G]
variable (w : Ω → ℝ) (v : Ξ → ℝ) (Y : Ω → G) (W : Ξ → G)

namespace Information

/-- Distribution of the independent sum. -/
def outputMass (x : G) : ℝ :=
  pointMass (fun a : Ω × Ξ => w a.1 * v a.2) (fun a => Y a.1 + W a.2) x

/-- Likelihood ratio of the output given an input label. -/
def ratio (i : Ω) (x : G) : ℝ :=
  pointMass v W (x - Y i) / outputMass w v Y W x

theorem outputMass_eq (x : G) :
    outputMass w v Y W x = ∑ i, w i * pointMass v W (x - Y i) := by
  classical
  unfold outputMass pointMass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [eq_sub_iff_add_eq', mul_ite, mul_zero]

theorem ratio_sum_le (x : G) : (∑ i, w i * ratio w v Y W i x) ≤ 1 := by
  simp only [ratio, ← mul_div_assoc, ← sum_div]
  rw [← outputMass_eq]
  exact div_self_le_one _

theorem outputMass_pos (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) (i : Ω) (j : Ξ) :
    0 < outputMass w v Y W (Y i + W j) :=
  discreteAtom_pos (fun a : Ω × Ξ => w a.1 * v a.2) (fun a => Y a.1 + W a.2)
    (fun a => mul_pos (hw a.1) (hv a.2)) (i, j)

theorem ratio_nonneg (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) (i : Ω) (x : G) :
    0 ≤ ratio w v Y W i x :=
  div_nonneg (pointMass_nonneg v W (fun j => (hv j).le) _)
    (pointMass_nonneg (fun a : Ω × Ξ => w a.1 * v a.2) (fun a => Y a.1 + W a.2)
      (fun a => (mul_pos (hw a.1) (hv a.2)).le) x)

theorem ratio_pos (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) (i : Ω) (j : Ξ) :
    0 < ratio w v Y W i (Y i + W j) := by
  rw [ratio, add_sub_cancel_left, pointMass_self]
  exact div_pos (discreteAtom_pos v W hv j) (outputMass_pos w v Y W hw hv i j)

theorem gain_eq_logs (hs : ∑ i, w i = 1) :
    gain w v Y W =
      ∑ i, w i * ∑ j, v j *
        (log (discreteAtom v W j) - log (outputMass w v Y W (Y i + W j))) := by
  calc
    _ = (∑ i, w i * ∑ j, v j * (-log (outputMass w v Y W (Y i + W j)))) -
        (∑ i, w i) * discreteEntropy v W := by
      rw [hs, one_mul]
      unfold gain discreteEntropy
      rw [Fintype.sum_prod_type]
      simp only [mul_sum, mul_assoc]
      rfl
    _ = _ := by
      unfold discreteEntropy
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by ring

theorem gain_eq_ratio (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 < v j) :
    gain w v Y W = ∑ i, w i * ∑ j, v j * log (ratio w v Y W i (Y i + W j)) := by
  rw [gain_eq_logs w v Y W hs]
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  refine sum_congr rfl fun j _ => ?_
  rw [ratio, add_sub_cancel_left, pointMass_self,
    log_div (discreteAtom_pos v W hv j).ne' (outputMass_pos w v Y W hw hv i j).ne']

private theorem row_bound (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) (ht : ∑ j, v j = 1)
    (F : Ω → G → ℝ) (C : ℝ) (hc : 0 < C) (hn : ∀ i x, 0 ≤ F i x)
    (hp : ∀ i j, 0 < F i (Y i + W j)) (i : Ω) :
    (∑ j, v j * (log (F i (Y i + W j)) - log (ratio w v Y W i (Y i + W j)) - log C)) ≤
      (∑ a, w a * ∑ b, v b * F i (Y a + W b)) / C - 1 := by
  let X := fun j => Y i + W j
  let V := fun a : Ω × Ξ => Y a.1 + W a.2
  let u := fun a : Ω × Ξ => w a.1 * v a.2 * (F i (V a) / C)
  have hu (a : Ω × Ξ) : 0 ≤ u a :=
    mul_nonneg (mul_pos (hw _) (hv _)).le (div_nonneg (hn _ _) hc.le)
  have hmass (x : G) : pointMass u V x = outputMass w v Y W x * (F i x / C) :=
    pointMass_tilt (fun a : Ω × Ξ => w a.1 * v a.2) V (fun z => F i z / C) x
  have hpos (j : Ξ) : 0 < pointMass u V (X j) := by
    rw [hmass]
    exact mul_pos (outputMass_pos w v Y W hw hv i j) (div_pos (hp i j) hc)
  have hrow (j : Ξ) : discreteAtom v X j = discreteAtom v W j := by
    classical
    simp only [discreteAtom, X, add_right_inj]
  refine le_trans (le_of_eq ?_) ((log_ratio_le v X u V hv ht hu hpos
    (discreteAtom_pos v X hv)).trans_eq ?_)
  · refine sum_congr rfl fun j _ => congrArg (v j * ·) ?_
    have ha := (discreteAtom_pos v W hv j).ne'
    have hb := (outputMass_pos w v Y W hw hv i j).ne'
    rw [log_div (hpos j).ne' (discreteAtom_pos v X hv j).ne', hrow, hmass]
    unfold X
    rw [ratio, add_sub_cancel_left, pointMass_self, log_div ha hb,
      log_mul hb (div_pos (hp i j) hc).ne', log_div (hp i j).ne' hc.ne']
    ring
  · rw [Fintype.sum_prod_type, sum_div]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [u, V]
    ring

end Information

open Information

variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 < v j) (ht : ∑ j, v j = 1)
include hw hs hv ht

/-- A test with total reference expectation at most C pays at most log C.
Strict positivity is only required on actual input-output pairs. -/
theorem gain_variational (F : Ω → G → ℝ) (C : ℝ) (hc : 0 < C)
    (hn : ∀ i x, 0 ≤ F i x) (hp : ∀ i j, 0 < F i (Y i + W j))
    (hb : (∑ i, w i * ∑ a, w a * ∑ b, v b * F i (Y a + W b)) ≤ C) :
    (∑ i, w i * ∑ j, v j * log (F i (Y i + W j))) ≤ gain w v Y W + log C := by
  have hu := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row_bound w v Y W hw hv ht F C hc hn hp i) (hw i).le
  have hr : (∑ i, w i * ((∑ a, w a * ∑ b, v b * F i (Y a + W b)) / C - 1)) ≤ 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hs, ← mul_div_assoc, ← sum_div]
    exact sub_nonpos.mpr ((div_le_one hc).mpr hb)
  have he := hu.trans hr
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, ht, one_mul] at he
  rw [gain_eq_ratio w v Y W hw hs hv]
  linarith only [he]

/-- Pointwise control after averaging over the input implies the same
bound against the independent output. -/
theorem gain_test (F : Ω → G → ℝ) (C : ℝ) (hc : 0 < C)
    (hn : ∀ i x, 0 ≤ F i x) (hp : ∀ i j, 0 < F i (Y i + W j))
    (hb : ∀ x, (∑ i, w i * F i x) ≤ C) :
    (∑ i, w i * ∑ j, v j * log (F i (Y i + W j))) ≤ gain w v Y W + log C := by
  refine gain_variational w v Y W hw hs hv ht F C hc hn hp ?_
  calc
    _ = ∑ a, w a * ∑ b, v b * ∑ i, w i * F i (Y a + W b) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
      ring
    _ ≤ ∑ a, w a * ∑ b, v b * C := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hb _) (hv b).le) (hw a).le
    _ = C := by simp only [← sum_mul, ht, hs, one_mul]

end EntropySubgroups

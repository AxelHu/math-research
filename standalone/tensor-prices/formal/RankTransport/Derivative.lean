module
public import RankTransport.Compact

/-!
# First variation of the finite Hellinger objective
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def raw (b s w : I → ℝ) (x : I → Bool) :=
  restricted b s x * ((weight w x)⁻¹) ^ 2

def rawTotal (b s w : I → ℝ) := ∑ x, raw b s w x

def rawMean (b s w : I → ℝ) (i : I) := meanBit (raw b s w) id i

def vary (w : I → ℝ) (i : I) (t : ℝ) : I → ℝ :=
  fun j => w j + if i = j then t else 0

omit [Fintype I] in
lemma vary_zero (w : I → ℝ) (i : I) : vary w i 0 = w := by
  funext j
  simp [vary]

omit [Fintype I] in
lemma vary_nonneg {w : I → ℝ} (hw : 0 ≤ w) (i : I) (t : ℝ) (h : -w i ≤ t) :
    0 ≤ vary w i t := by
  intro j
  by_cases he : i = j
  · subst j
    simp only [vary, Pi.zero_apply, ↓reduceIte]
    linarith
  simpa [vary,he] using (show 0 ≤ w j from hw j)

lemma expense_vary (b w : I → ℝ) (i : I) (t : ℝ) :
    expense b (vary w i t) = expense b w + b i * t := by
  simp [expense,vary,mul_add,mul_ite,sum_add_distrib,add_assoc]

lemma weight_vary (w : I → ℝ) (i : I) (t : ℝ) (x : I → Bool) :
    weight (vary w i t) x = weight w x + t * bit (x i) := by
  simp [weight,penalty,vary,add_mul,ite_mul,sum_add_distrib,add_assoc]

lemma derivative_response (b s w : I → ℝ) (hw : 0 ≤ w) (i : I) :
    HasDerivAt (fun t => response b s (vary w i t)) (-rawMean b s w i) 0 := by
  unfold response rawMean meanBit
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum (fun x _ => ?_)
  simp_rw [weight_vary]
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const (bit (x i))).const_add (weight w x)
  have hn : weight w x + 0 * bit (x i) ≠ 0 := by simpa using (weight_pos hw x).ne'
  refine ((hx.fun_inv hn).const_mul (restricted b s x)).congr_deriv ?_
  simp [raw, div_eq_mul_inv]
  ring

def gradient (b s w : I → ℝ) (i : I) :=
  b i * response b s w - expense b w * rawMean b s w i

lemma derivative_objective (b s w : I → ℝ) (hw : 0 ≤ w) (i : I) :
    HasDerivAt (fun t => objective b s (vary w i t)) (gradient b s w i) 0 := by
  have hx : HasDerivAt (fun t => expense b (vary w i t)) (b i) 0 := by
    simp_rw [expense_vary]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (b i)).const_add (expense b w))
  refine (hx.fun_mul (derivative_response b s w hw i)).congr_deriv ?_
  simp [vary_zero,gradient,sub_eq_add_neg]

lemma optimum_gradient (b s w : I → ℝ) (hw : 0 ≤ w)
    (hmin : ∀ v, 0 ≤ v → objective b s w ≤ objective b s v) (i : I) :
    0 ≤ gradient b s w i ∧ (0 < w i → gradient b s w i = 0) := by
  have hd := derivative_objective b s w hw i
  constructor
  · refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    refine Filter.Eventually.mono (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))
      (fun t ht => ?_)
    have ht' : 0 < t := ht
    have hn := vary_nonneg hw i t ((neg_nonpos.mpr (hw i)).trans ht'.le)
    simp only [zero_add, vary_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hmin _ hn))
  intro hi
  have hm : IsLocalMin (fun t => objective b s (vary w i t)) 0 := by
    refine (eventually_gt_nhds (neg_neg_of_pos hi)).mono (fun t ht => ?_)
    simp only [vary_zero]
    exact hmin _ (vary_nonneg hw i t ht.le)
  exact hm.hasDerivAt_eq_zero hd

omit [DecidableEq I] in
lemma raw_nn (b s w : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1)
    (x : I → Bool) : 0 ≤ raw b s w x :=
  mul_nonneg (restricted_nn _ _ hs hs1 _) (sq_nonneg _)

lemma raw_pos (b s w : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i < 1) :
    0 < rawTotal b s w := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f := raw b s w)
    (fun x _ => raw_nn _ _ _ hs (fun i => (hs1 i).le) _) (mem_univ (zeroWord I)))
  simpa [raw,weight_origin] using restricted_zero_pos b s hs1

lemma raw_expand (b s w : I → ℝ) (hw : 0 ≤ w) :
    response b s w = rawTotal b s w + ∑ i, w i * rawMean b s w i := by
  calc
    _ = ∑ x, (raw b s w x * weight w x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [raw, mul_assoc, sq, mul_assoc, inv_mul_cancel₀ (weight_pos hw x).ne', mul_one]
    _ = _ := by
      unfold rawTotal rawMean meanBit
      simp only [weight,penalty,mul_add,mul_one,mul_sum,sum_add_distrib,id_eq]
      rw [sum_comm (s := univ) (t := univ)]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
      ring

lemma optimum_normalization (b s w : I → ℝ) (hw : 0 ≤ w)
    (hm : ∀ v, 0 ≤ v → objective b s w ≤ objective b s v) :
    response b s w = expense b w * rawTotal b s w := by
  have he : (∑ i, b i * w i) * response b s w =
      expense b w * ∑ i, w i * rawMean b s w i := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    have ha := (optimum_gradient b s w hw hm i).2 ((hw i).lt_of_ne (Ne.symm hi))
    unfold gradient at ha
    calc
      _ = w i * (b i * response b s w) := by ring
      _ = _ := by rw [sub_eq_zero.mp ha]; ring
  have hg := congrArg (fun z => expense b w * z) (raw_expand b s w hw)
  unfold expense at *
  linarith

end
end PhasePrices.RankTransport

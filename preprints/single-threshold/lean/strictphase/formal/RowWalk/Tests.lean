import RowWalk.Angles
import RowWalk.Average

/-! # A uniform logarithmic test at a single length -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Motion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    {L S : Type*} {T : L → Action V} {n : ℕ}
    {u : S → V} {step : S → L → S}

def walk (T : L → Action V) : {n : ℕ} → Word L n → Action V
  | 0, _ => LinearEquiv.refl ℝ V
  | n+1,w => (T (w 0)).trans (walk T (n := n) (Fin.tail w))

lemma walk_cons (T : L → Action V) (i : L) (w : Word L n) (x : V) :
    walk T (n := n+1) (Fin.cons i w) x = walk T w (T i x) := by
  simp only [walk,Fin.cons_zero,Fin.tail_cons,LinearEquiv.trans_apply]

structure Motion (T : L → Action V) (u : S → V) (step : S → L → S) : Prop where
  unit : ∀ s, ‖u s‖ = 1
  act : ∀ s i, T i (u s) = ‖T i (u s)‖ • u (step s i)

namespace Motion
variable (h : Motion T u step)
include h

theorem iterate (w : Word L n) (s : S) :
    walk T w (u s) = ‖walk T w (u s)‖ • u (travel step w s) := by
  induction n generalizing s with
  | zero =>
    change u s = ‖u s‖ • u s
    rw [h.unit,one_smul]
  | succ n ih =>
    rw [← Fin.cons_self_tail w,walk_cons,travel_cons,h.act,map_smul,norm_smul,
      Real.norm_of_nonneg (norm_nonneg _),SemigroupAction.mul_smul]
    exact congrArg (fun x ↦ ‖T (w 0) (u s)‖ • x) (ih _ _)

theorem telescope (i : L) (w : Word L n) (s : S) :
    log ‖walk T (n := n+1) (Fin.cons i w) (u s)‖ =
      log ‖T i (u s)‖ + log ‖walk T w (u (step s i))‖ := by
  conv_lhs => rw [walk_cons,h.act,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  exact log_mul (norm_ne_zero_iff.mpr ((T i).map_ne_zero_iff.mpr
    (norm_ne_zero_iff.mp ((h.unit s).trans_ne one_ne_zero))))
      (norm_ne_zero_iff.mpr ((walk T w).map_ne_zero_iff.mpr
        (norm_ne_zero_iff.mp ((h.unit (step s i)).trans_ne one_ne_zero))))

end Motion

abbrev Sphere (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ = 1}

def advance (T : L → Action V) (x : Sphere V) (i : L) : Sphere V :=
  ⟨normalize (T i x), normalized ((T i).map_ne_zero_iff.mpr
    (norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)))⟩

theorem sphere_motion (T : L → Action V) :
    Motion T (Subtype.val : Sphere V → V) (advance T) :=
  ⟨fun x ↦ x.property,fun x i ↦ (recover_norm (T i x)).symm⟩

def angle (u : S → V) (s t : S) := area (u s) (u t)

def power (u : S → V) (α : ℝ) (s t : S) := (angle u s t)^α

end Motion

section Negative

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}

/-- A finite sufficient test.  The width bound need not be optimal. -/
structure Test (p : Measure L) (T : L → Action V) (n : ℕ) where
  length : 0 < n
  a : Word L n → ℝ
  positive : ∀ w, 0 < a w
  major : ∀ w, Width (walk T w) (a w)
  level : ℝ
  lower : ∀ x, ‖x‖ = 1 → level ≤ mean p (fun w : Word L n ↦ log ‖walk T w x‖)
  gap : mean p (fun w ↦ log (a w)) < 2 * level

def changeLog (T : L → Action V) (a : Word L n → ℝ) (x y : V) (w : Word L n) : ℝ :=
  log (a w) - log ‖walk T w x‖ - log ‖walk T w y‖

def cap (T : L → Action V) (a : Word L n → ℝ) :=
  1 + ∑ w, (|log (a w)| + 2 * log (bound (walk T w)))

omit [MeasurableSpace L] in
lemma cap_pos (T : L → Action V) (a : Word L n → ℝ) : 0 < cap T a := by
  refine lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun w _ ↦ ?_)
  exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (log_nonneg (bound_one _)))

omit [MeasurableSpace L] in
theorem cap_le (T : L → Action V) (a : Word L n → ℝ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (w : Word L n) :
    |changeLog T a x y w| ≤ cap T a := by
  unfold cap changeLog
  refine le_trans ?_ ((Finset.single_le_sum
    (f := fun v ↦ |log (a v)| + 2*log (bound (walk T v)))
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
      (log_nonneg (bound_one _)))) (Finset.mem_univ w)).trans
        (le_add_of_nonneg_left zero_le_one))
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (log_bound (walk T w) hy)).trans
  linarith [log_bound (walk T w) hx]

omit [FiniteDimensional ℝ V] in
theorem Test.estimate (b : Test p T n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    mean p (changeLog T b.a x y) ≤ -(2*b.level - mean p (fun w ↦ log (b.a w))) := by
  unfold changeLog
  rw [mean_sub,mean_sub]
  linarith [b.lower x hx,b.lower y hy]

variable [MeasurableSingletonClass L] [IsProbabilityMeasure p]

theorem Test.exponent (b : Test p T n) :
    ∃ α q : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < q ∧ q < 1 ∧
    ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      mean p (fun w ↦ Real.exp (α * changeLog T b.a x y w)) ≤ q := by
  obtain ⟨α,q,hα,hα',hq,hq',hf⟩ :=
    small_power p n (sub_pos.mpr b.gap) (cap_pos T b.a)
  exact ⟨α,q,hα,hα',hq,hq',fun x y hx hy ↦
    hf _ (cap_le _ _ hx hy) (b.estimate hx hy)⟩

end Negative

section Ratio

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}

namespace Motion

variable (h : Motion T u step)
include h

omit [Fintype L] [MeasurableSpace L] in
theorem distortion (ha : ∀ w, 0 < a w) (hw : ∀ w, Width (walk T w) (a w))
    (s t : S) (w : Word L n) :
    angle u (travel step w s) (travel step w t) ≤
      Real.exp (changeLog T a (u s) (u t) w) * angle u s t := by
  have hs := norm_pos (walk T w) (h.unit s)
  have ht := norm_pos (walk T w) (h.unit t)
  have hp := (hw w).ratio (h.unit s) (u t)
  have he := area_scale hs.le ht.le (u (travel step w s)) (u (travel step w t))
  rw [← h.iterate,← h.iterate] at he
  rw [he] at hp
  unfold angle changeLog
  rw [Real.exp_sub,Real.exp_sub,exp_log (ha w),exp_log hs,exp_log ht,
    div_div,div_mul_eq_mul_div]
  exact (le_div_iff₀' (mul_pos hs ht)).mpr hp

omit [Fintype L] [MeasurableSpace L] in
lemma distort_power (ha : ∀ w, 0 < a w) (hw : ∀ w, Width (walk T w) (a w))
    (hα : 0 ≤ α) (s t : S) (w : Word L n) :
    power u α (travel step w s) (travel step w t) ≤
      Real.exp (α * changeLog T a (u s) (u t) w) * power u α s t := by
  apply (Real.rpow_le_rpow (area_nonneg _ _) (h.distortion ha hw s t w) hα).trans
  unfold power angle
  rw [Real.mul_rpow (exp_pos _).le (area_nonneg _ _),← Real.exp_mul,mul_comm _ α]

variable [MeasurableSingletonClass L] [IsProbabilityMeasure p]

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem averaged (ha : ∀ w, 0 < a w) (hw : ∀ w, Width (walk T w) (a w))
    (hα : 0 ≤ α) (s t : S) {q : ℝ}
    (hq : mean p (fun w ↦ Real.exp (α * changeLog T a (u s) (u t) w)) ≤ q) :
    mean p (fun w : Word L n ↦ power u α (travel step w s) (travel step w t)) ≤
      q * power u α s t := by
  apply (mean_le p (h.distort_power ha hw hα s t)).trans
  rw [mean_right]
  exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (area_nonneg _ _) _)

theorem finite (p : Measure L) [IsProbabilityMeasure p] (hα : 0 ≤ α) (k : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ s t,
    mean p (fun w : Word L k ↦ power u α (travel step w s) (travel step w t)) ≤
      q * power u α s t := by
  let a : Word L k → ℝ := fun w ↦ bound (walk T w)^2
  refine ⟨Real.exp (α * cap T a),(exp_pos _).le,fun s t ↦
    h.averaged (a := a) (fun w ↦ pow_pos (bound_pos _) _) (fun _ ↦ basic_width _)
      hα s t ?_⟩
  conv_rhs => rw [← mean_const p k (Real.exp _)]
  exact mean_le p fun w ↦ exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cap_le _ _ (h.unit s) (h.unit t) w)) hα)

end Motion

end Ratio

end RowWalk
end

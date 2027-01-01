import Escape.Remaining
import Escape.Height

/-! # Restarting the walk from its current direction -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Relative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}
open Projection

def score (x : Sphere V) (B : Action V) := level B x

omit [FiniteDimensional ℝ V] in
theorem Monitor.maximum (h : Monitor p T ε) (x : Sphere V) (m : ℕ) :
    ever (chain p T) (score x) h.M m (identity V) ≤ ε :=
  (ever_harmonic (h.nn x) (h.harmonic x) (h.high x) _ _).trans (h.low x)

lemma pushed_bound (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V)
    {z u : ℝ} (hz : score x B + u ≤ z) (C : Action V) (m : ℕ) :
    ever (chain p T) (score x) z m (B.trans C) ≤
      ever (chain p T) (score (next B x)) u m C := by
  induction m generalizing C with
  | zero =>
    rw [ever]
    split
    · rename_i high
      exact (ever_one _ _ (show u ≤ score (next B x) C from
        le_of_add_le_add_left ((hz.trans high).trans (level_chain hd B C x)))).ge
    · exact ever_nn _ _ _ _ _
  | succ m ih =>
    by_cases hC : u ≤ score (next B x) C
    · rw [ever_one _ _ hC]
      exact ever_le _ _ _ _ _
    have ht : ¬ z ≤ score x (B.trans C) := by
      intro h
      exact hC (le_of_add_le_add_left ((hz.trans h).trans (level_chain hd B C x)))
    rw [ever,if_neg ht,ever,if_neg hC]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ih (C.trans (T i))) measureReal_nonneg

theorem later_shift (hd : 1 < Module.finrank ℝ V) (B : Action V) (x : Sphere V)
    {z u : ℝ} (hz : score x B + u ≤ z) (C : Action V) (k m : ℕ) :
    later (chain p T) (score x) z k m (B.trans C) ≤
      later (chain p T) (score (next B x)) u k m C := by
  induction k generalizing C with
  | zero => exact pushed_bound hd _ _ hz _ _
  | succ k ih =>
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ih (C.trans (T i))) measureReal_nonneg

theorem Monitor.safe (h : Monitor p T ε) (hd : 1 < Module.finrank ℝ V)
    (B : Action V) (x : Sphere V) {z : ℝ} (hz : score x B + h.M ≤ z) (k m : ℕ) :
    later (chain p T) (score x) z k m B ≤ ε :=
  (later_shift (p := p) (T := T) hd B x hz (identity V) k m).trans
    ((later_inside _ _ _ _ _ _).trans (h.maximum _ _))

end Relative

section Allowance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}
    {n : ℕ}

omit [FiniteDimensional ℝ V] in
lemma realize (p : Measure L) [IsProbabilityMeasure p] (T : L → Action V)
    (w : Word L n) (B : Action V) :
    travel (chain p T).move w B = B.trans (walk T w) := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail w,travel_cons,ih]
    ext x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,walk_cons]
    rfl

omit [FiniteDimensional ℝ V] in
theorem read_mean (f : Action V → ℝ) (n : ℕ) (B : Action V) :
    (chain p T).atTime f n B = mean p (fun w : Word L n ↦ f (B.trans (walk T w))) := by
  rw [expect p (fun _ _ ↦ rfl)]
  simp only [realize]

omit [FiniteDimensional ℝ V] in
lemma harmonic_time (h : Monitor p T ε) (x : Sphere V) (n : ℕ) :
    (chain p T).atTime (h.H x) n = h.H x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Chain.time_succ,ih]; exact funext (h.harmonic x)

variable {a η : ℝ}

omit [FiniteDimensional ℝ V] in
theorem one_good (h : Monitor p T ε) (x : Sphere V) {f : Action V → ℝ}
    (ha : 0 ≤ a) (B : Action V) (w : Word L n) (hw : η ≤ weight p w)
    (hg : f (B.trans (walk T w)) ≤ ε)
    (hb : ∀ C, f C ≤ h.H x C + ε + a) :
    (chain p T).atTime f n B ≤ h.H x B + ε + (1-η)*a := by
  let g := fun C ↦ h.H x C + ε + a
  have hm : (chain p T).atTime g n B = h.H x B + ε + a := by
    unfold g
    rw [Chain.time_add _ _ (fun _ ↦ a)]
    simp only [Chain.time_add _ _ (fun _ ↦ ε),Chain.time_const,harmonic_time]
  have hh : η*a ≤ (chain p T).atTime g n B - (chain p T).atTime f n B := by
    rw [read_mean,read_mean,← mean_sub]
    let r := fun v : Word L n ↦ weight p v *
      (g (B.trans (walk T v)) - f (B.trans (walk T v)))
    have hr (v) : 0 ≤ r v := mul_nonneg (weight_nn _ _) (sub_nonneg.mpr (hb _))
    refine le_trans ?_ (Finset.single_le_sum (f := r) (fun v _ ↦ hr v) (Finset.mem_univ w))
    have hv : a ≤ g (B.trans (walk T w)) - f (B.trans (walk T w)) := by
      unfold g
      linarith [h.nn x (B.trans (walk T w))]
    exact mul_le_mul hw hv ha (weight_nn _ _)
  linarith

end Allowance

end Escape
end

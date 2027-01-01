import RowWalk.Tests

/-! # Synchronous coupling and loss after discounting initial letters -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Sync

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}

open Projection

omit [MeasurableSpace L] [Fintype L] in
lemma pair_travel (step : S → L → S) (w : Word L n) (s t : S) :
    travel (fun x : S × S ↦ fun i ↦ (step x.1 i,step x.2 i)) w (s,t) =
      (travel step w s,travel step w t) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail w,travel_cons,travel_cons,travel_cons]
    exact ih _ _ _

variable [MeasurableSingletonClass L] [IsProbabilityMeasure p]

lemma sync_expect (p : Measure L) [IsProbabilityMeasure p] (step : S → L → S)
    (d : S → S → ℝ) (k : ℕ) (s t : S) :
    (directions p step).synchronous.atTime (fun x ↦ d x.1 x.2) k (s,t) =
      mean p (fun w : Word L k ↦ d (travel step w s) (travel step w t)) := by
  rw [expect p (fun _ _ ↦ rfl)]
  apply congrArg (mean p)
  funext w
  rw [show (directions p step).synchronous.move =
    (fun x : S × S ↦ fun i ↦ (step x.1 i,step x.2 i)) from rfl,pair_travel]

/-- No regularity assumptions on S.  Both the whole sphere and
the smaller space of actual moving frames have this property. -/
theorem Test.synchronize (b : Test p T n) (h : Motion T u step) :
    ∃ α q K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < q ∧ q < 1 ∧ 0 ≤ K ∧
      (directions p step).Coupling (power u α) (decay K q n) := by
  obtain ⟨α,q,hα,ha,hq,hu,he⟩ := b.exponent
  choose k hk ht using h.finite p hα.le
  let K := ∑ j ∈ Finset.range n, k j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ hk j
  let P := (directions p step).synchronous
  let d := fun x : S × S ↦ power u α x.1 x.2
  have hb : ∀ x : S × S, P.atTime d n x ≤ q*d x := by
    rintro ⟨s,t⟩
    rw [show P.atTime d n (s,t) = _ from sync_expect p step (power u α) n s t]
    exact h.averaged b.positive b.major hα.le s t (he _ _ (h.unit s) (h.unit t))
  have hs : ∀ j < n, ∀ x : S × S, P.atTime d j x ≤ K*d x := by
    rintro j hj ⟨s,t⟩
    rw [show P.atTime d j (s,t) = _ from sync_expect p step (power u α) j s t]
    refine (ht j s t).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (area_nonneg _ _) _))
    exact Finset.single_le_sum (fun j _ ↦ hk j) (Finset.mem_range.mpr hj)
  refine ⟨α,q,K,hα,ha,hq,hu,hK,fun _ _ _ ↦ rfl,fun s t ↦ ?_,fun s t ↦ ?_,
    decay_nn hK hq.le n,decay_summable hK hq.le hu b.length,?_⟩
  · exact Real.rpow_nonneg (area_nonneg _ _) _
  · exact Real.rpow_le_one (area_nonneg _ _) (area_unit (h.unit s) (h.unit t)) hα.le
  · exact fun j s t ↦ iterate_blocks hq.le b.length hb hs j (s,t)

end Sync

section LetterLoss

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}

open Projection

def speed (T : L → Action V) := ∑ i, 2 * bound (T i)^2

omit [MeasurableSpace L] in
lemma speed_nn (T : L → Action V) : 0 ≤ speed T :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)

omit [MeasurableSpace L] in
lemma speed_bound (T : L → Action V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (i : L) :
    |log ‖T i x‖ - log ‖T i y‖| ≤ speed T * area x y := by
  exact (log_lip (T i) hx hy).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j ↦ 2 * bound (T j)^2)
      (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ i)) (area_nonneg _ _))

def disparity (T : L → Action V) (k : ℕ) (x y : V) (w : Word L n) :=
  max (|log ‖walk T w x‖ - log ‖walk T w y‖| - k * speed T) 0

def lips (u : S → V) (α : ℝ) (x : S × S) := power u α x.1 x.2

namespace Motion

variable (h : Motion T u step)
include h

omit [MeasurableSpace L] in
lemma letter (s t : S) (i : L) (ha : α ≤ 1) :
    |log ‖T i (u s)‖ - log ‖T i (u t)‖| ≤ speed T * power u α s t :=
  (speed_bound T (h.unit s) (h.unit t) i).trans
    (mul_le_mul_of_nonneg_left (weaker_power (area_nonneg _ _)
      (area_unit (h.unit s) (h.unit t)) ha) (speed_nn _))

omit [MeasurableSpace L] [Fintype L] [FiniteDimensional ℝ V] in
lemma split_disparity (i : L) (w : Word L n) (s t : S) :
    |log ‖walk T (n := n+1) (Fin.cons i w) (u s)‖ -
      log ‖walk T (n := n+1) (Fin.cons i w) (u t)‖| ≤
    |log ‖T i (u s)‖ - log ‖T i (u t)‖| +
      |log ‖walk T w (u (step s i))‖ - log ‖walk T w (u (step t i))‖| := by
  rw [h.telescope,h.telescope,add_sub_add_comm]
  exact abs_add_le _ _

omit [MeasurableSpace L] in
lemma spend_one (i : L) (w : Word L n) (s t : S) (k : ℕ) :
    disparity T (n := n+1) (k+1) (u s) (u t) (Fin.cons i w) ≤
      disparity T k (u (step s i)) (u (step t i)) w := by
  unfold disparity
  have hb := (speed_bound T (h.unit s) (h.unit t) i).trans
    (mul_le_of_le_one_right (speed_nn T) (area_unit (h.unit s) (h.unit t)))
  refine max_le_max ?_ le_rfl
  push_cast
  linarith [h.split_disparity i w s t]

end Motion

end LetterLoss

section TailSum

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
    [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection

omit [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma shift_sum (P : Chain S L) (f : S → ℝ) (k m : ℕ) (s : S) (C : ℝ) :
    P.step (fun t ↦ C * ∑ j ∈ Finset.range m, P.atTime f (j+k) t) s =
      C * ∑ j ∈ Finset.range m, P.atTime f (j+(k+1)) s := by
  rw [Chain.step_smul,Chain.step_sum _ _ (fun j ↦ P.atTime f (j+k))]
  simp only [← Nat.add_assoc,Chain.time_succ]

namespace Motion
variable (h : Motion T u step)
include h

theorem budget (ha : α ≤ 1) (m k : ℕ) (s t : S) :
    mean p (disparity (n := m) T k (u s) (u t)) ≤
      speed T * ∑ j ∈ Finset.range m, (directions p step).synchronous.atTime
        (lips u α) (j+k) (s,t) := by
  let P := (directions p step).synchronous
  induction m generalizing k s t with
  | zero =>
    rw [mean_empty,Finset.range_zero,Finset.sum_empty,mul_zero]
    change max (|log ‖u s‖ - log ‖u t‖| - k * speed T) 0 ≤ 0
    rw [h.unit,h.unit,sub_self,abs_zero]
    exact max_le (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (speed_nn _))) le_rfl
  | succ m ih =>
    let F := fun (k : ℕ) (x : S × S) ↦ mean p (disparity (n := m) T k (u x.1) (u x.2))
    have recBound (r : ℕ) : P.step (F r) (s,t) ≤
        speed T * ∑ j ∈ Finset.range m, P.atTime (lips u α) (j+(r+1)) (s,t) := by
      rw [← shift_sum]
      exact P.step_mono fun i ↦ ih r _ _
    rw [mean_cons]
    cases k with
    | zero =>
      rw [Finset.sum_range_succ',zero_add,Chain.time_zero,add_comm _ (lips _ _ _),mul_add]
      apply le_trans _ (add_le_add le_rfl (recBound 0))
      rw [show speed T * lips u α (s,t) =
          ∑ i, p.real {i} * (speed T * lips u α (s,t)) by
        rw [← Finset.sum_mul,Address.sum_weights p,one_mul]]
      unfold Chain.step
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change _ ≤ p.real {i} * _ + p.real {i} *
        mean p (disparity T (n := m) 0 (u (step s i)) (u (step t i)))
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      conv_rhs => lhs; rw [← mean_const p m (speed T * lips u α (s,t))]
      rw [← mean_add]
      apply mean_le
      intro w
      simp only [disparity,Nat.cast_zero,zero_mul,sub_zero,max_eq_left (abs_nonneg (_ : ℝ))]
      exact (h.split_disparity i w s t).trans (add_le_add (h.letter s t i ha) le_rfl)
    | succ k =>
      apply le_trans _ ((recBound k).trans ?_)
      · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (mean_le p fun w ↦ h.spend_one i w s t k) measureReal_nonneg
      · rw [Finset.sum_range_succ]
        apply mul_le_mul_of_nonneg_left _ (speed_nn _)
        apply le_add_of_nonneg_right
        rw [expect p (fun _ _ ↦ rfl)]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (weight_nn _ _)
          (Real.rpow_nonneg (area_nonneg _ _) _)

end Motion

end TailSum

end RowWalk
end

import RowWalk.Frames
import RowWalk.Loss

/-! # From averaged operator growth to drift of the actual projected walk -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Height

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}

def increment (p : Measure L) (T : L → Action V) (u : S → V) (s : S) (i : L) :=
  log ‖T i (u s)‖ - log (p.real {i})

def levelLog (p : Measure L) (w : Word L n) := ∑ i, log (p.real {w i})

def cost (p : Measure L) := ∑ i, p.real {i} * log (p.real {i})

omit [Fintype L] in
lemma levelLog_cons (p : Measure L) (i : L) (w : Word L n) :
    levelLog (n := n+1) p (Fin.cons i w) = log (p.real {i}) + levelLog p w := by
  rw [levelLog,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,levelLog]

omit [Fintype L] in
lemma levelLog_eq (hp : ∀ i, 0 < p.real {i}) (w : Word L n) :
    levelLog p w = log (weight p w) :=
  (Real.log_prod (fun i _ ↦ (hp (w i)).ne')).symm

variable [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection

lemma mean_cost (p : Measure L) [IsProbabilityMeasure p] (m : ℕ) :
    mean p (levelLog (n := m) p) = m * cost p := by
  induction m with
  | zero => simp [mean_empty,levelLog]
  | succ m ih =>
    rw [mean_cons]
    simp only [levelLog_cons,mean_add,mean_const,ih,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,Address.sum_weights p,one_mul]
    unfold cost
    push_cast
    ring

namespace Motion
variable (h : Motion T u step)
include h

omit [FiniteDimensional ℝ V] in
theorem read_height (p : Measure L) [IsProbabilityMeasure p]
    (w : Word L n) (s : S) (y : ℝ) :
    (travel ((directions p step).lift (increment p T u)).move w (s,y)).2 =
      y + log ‖walk T w (u s)‖ - levelLog p w := by
  induction n generalizing s y with
  | zero =>
    change y = y + log ‖u s‖ - levelLog p w
    simp [h.unit,levelLog]
  | succ n ih =>
    rw [← Fin.cons_self_tail w,travel_cons,levelLog_cons,h.telescope]
    refine (ih (Fin.tail w) (step s (w 0)) (y + increment p T u s (w 0))).trans ?_
    unfold increment
    ring

omit [FiniteDimensional ℝ V] in
theorem drift_eq (p : Measure L) [IsProbabilityMeasure p] (s : S) (m : ℕ) :
    (directions p step).driftRate (increment p T u) s m =
      (m:ℝ)⁻¹ * (mean p (fun w : Word L m ↦ log ‖walk T w (u s)‖) - m * cost p) := by
  rw [Chain.driftRate,expect p (fun _ _ ↦ rfl)]
  simp only [h.read_height,zero_add,mean_sub,mean_cost]

end Motion

end Height

section Center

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

def opRate (p : Measure L) (T : L → Action V) (m : ℕ) :=
  (m:ℝ)⁻¹ * mean p (logOp T (n := m))

/-- Any choice of initial unit vector at each length. -/
theorem Test.negligible (b : Test p T n) (x : ℕ → V) (hx : ∀ m, ‖x m‖ = 1) :
    Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹ * mean p (loss T (n := m) (x m))) atTop (𝓝 0) := by
  obtain ⟨R,_,h⟩ := b.mean_loss
  have hinv : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹ * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const R
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
  · intro m
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (weight_nn _ _) (loss_nn T (hx m) w))
  · intro m
    exact mul_le_mul_of_nonneg_left (h m _ (hx m)) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem Test.drift (b : Test p T n) (h : Motion T u step)
    (hc : Tendsto (opRate p T) atTop (𝓝 (cost p))) (s : S) :
    Tendsto ((directions p step).driftRate (increment p T u) s) atTop (𝓝 0) := by
  have hv := b.negligible (fun _ ↦ u s) (fun _ ↦ h.unit s)
  have hr := ((hc.sub_const (cost p)).sub hv)
  rw [sub_self,sub_zero] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hp : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [h.drift_eq,opRate,show loss T (n := m) (u s) =
    (fun w ↦ logOp T w - log ‖walk T w (u s)‖) from rfl,mean_sub]
  field_simp
  ring

/-- Boundedness, including the information charge. -/
def envelope (p : Measure L) (T : L → Action V) :=
  ∑ i, (log (bound (T i)) + |log (p.real {i})|)

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
lemma envelope_nn (p : Measure L) (T : L → Action V) : 0 ≤ envelope p T :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (log_nonneg (bound_one _)) (abs_nonneg _)

namespace Motion
variable (h : Motion T u step)
include h
omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem bounded (s : S) (i : L) : |increment p T u s i| ≤ envelope p T := by
  exact (abs_sub _ _).trans ((add_le_add (log_bound _ (h.unit s)) le_rfl).trans
    (Finset.single_le_sum (f := fun j ↦ log (bound (T j)) + |log (p.real {j})|)
      (fun _ _ ↦ add_nonneg (log_nonneg (bound_one _)) (abs_nonneg _)) (Finset.mem_univ i)))

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem variation (ha : α ≤ 1) (s t : S) (i : L) :
    |increment p T u s i - increment p T u t i| ≤ speed T * power u α s t := by
  rw [increment,increment,sub_sub_sub_cancel_right]
  exact h.letter s t i ha
end Motion

end Center

section System

open MeasureTheory FlagRecovery.Barrier
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} {n : ℕ} {A : L → InvertibleMatrix I}

def rowAction (r : ℕ) (A : L → InvertibleMatrix I) (i : L) : Action (Exterior I r) where
  toLinearMap := pull r (A i)
  invFun := pull r (A i)⁻¹
  left_inv := undo r (A i)
  right_inv := fun x ↦ by simpa only [inv_inv] using undo r (A i)⁻¹ x

def update (A : L → InvertibleMatrix I) (X : Frame I r) (i : L) := X.evolve (A i)

theorem actual (r : ℕ) (A : L → InvertibleMatrix I) :
    Motion (rowAction r A) Frame.blade (update A) := by
  refine ⟨Frame.unit,fun X i ↦ ?_⟩
  change pull r (A i) X.blade = ‖pull r (A i) X.blade‖ • (X.evolve (A i)).blade
  rw [← X.jacobian_eq,X.advance]

def matrices (A : L → InvertibleMatrix I) : {m : ℕ} → Word L m → InvertibleMatrix I
  | 0,_ => 1
  | m+1,w => A (w 0) * matrices A (m := m) (Fin.tail w)

theorem walk_matrix (r : ℕ) (A : L → InvertibleMatrix I) (w : Word L n) :
    (walk (rowAction r A) w).toLinearMap = pull r (matrices A w) := by
  induction n with
  | zero => rw [matrices,pull_one]; rfl
  | succ n ih =>
    rw [matrices,pull_mul,← ih]
    rfl

lemma read_norm (A : L → InvertibleMatrix I) (X : Frame I r) (w : Word L n) :
    ‖walk (rowAction r A) w X.blade‖ = X.jacobian (matrices A w) := by
  rw [X.jacobian_eq,← walk_matrix]
  rfl

variable [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
open Projection

theorem projected_height (hp : ∀ i, 0 < p.real {i}) (A : L → InvertibleMatrix I)
    (X : Frame I r) (w : Word L n) :
    let P := (directions p (update A (r := r))).lift (increment p (rowAction r A) Frame.blade)
    (travel P.move w (X,0)).2 =
      log (X.jacobian (matrices A w)) - log (weight p w) := by
  exact ((actual r A).read_height p w X 0).trans (by rw [zero_add,read_norm,levelLog_eq hp])

end System

end RowWalk
end

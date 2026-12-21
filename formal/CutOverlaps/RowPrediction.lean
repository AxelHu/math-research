import CutOverlaps.LayoutWindow

/-! The predictive law of the current residual. It is a function
only of the actual prefix, the multiplier of the current spelling
and its shifted physical cell. No future marker is used. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Tariff
variable (θ : K → Fin 3) (D t : ℕ) (j : Fin m) (x : Samples q)

def tag (u : ℕ) := (Reference.grid θ).cell u (a.location s c q j x)

def digitBlock (z : Path A) :=
  let v := (a.frames s c).field q x j z
  fun i => (Reference.grid θ).cell (t+D) v i - (2:ℤ)^D*(Reference.grid θ).cell t v i

def residual := a.digitBlock s c q θ D t j x (Rectangle.value q j x)

def model := Kernel.push ((a.frames s c).currentRows q θ t x j)
  (a.digitBlock s c q θ D t j x)

def prediction := capped (limit K D)
  ((a.model s c q θ D t j x).atom (a.residual s c q θ D t j x))

theorem residual_eq :
    a.residual s c q θ D t j x =
      fun i => a.tag s c q θ j x (t+D) i - (2:ℤ)^D*a.tag s c q θ j x t i := rfl

theorem prediction_range :
    0 ≤ a.prediction s c q θ D t j x ∧ a.prediction s c q θ D t j x ≤ limit K D :=
  clipped (zero_le_one.trans (one_le _)) ((valid_atom _).1 _) ((valid_atom _).le_one _)

theorem model_mean (f : (K → ℤ) → ℝ) :
    (a.model s c q θ D t j x).mean f = Cell.average (q j)
      ((a.frames s c).key q θ t x j) (fun z => f (a.digitBlock s c q θ D t j x z))
        (Rectangle.value q j x) := by
  rw [Cell.weights]
  exact Packet.row_mean (q j) ((a.frames s c).key q θ t x j) (x j)
    (fun z => f (a.digitBlock s c q θ D t j x z))

theorem model_atom {y : Samples q}
    (field : (a.frames s c).field q y j = (a.frames s c).field q x j)
    (mark : (a.frames s c).marks q y j = (a.frames s c).marks q x j)
    (cell : a.tag s c q θ j y t = a.tag s c q θ j x t) :
    (a.model s c q θ D t j y).atom = (a.model s c q θ D t j x).atom := by
  let w := a.frames s c
  have ep : w.key q θ t y j = w.key q θ t x j := by
    unfold Frames.key
    rw [show w.field q y j = w.field q x j from field]
  have code : w.key q θ t x j (Rectangle.value q j y) =
      w.key q θ t x j (Rectangle.value q j x) := by
    conv_lhs => rw [←ep]
    exact Prod.ext mark cell
  have value : a.digitBlock s c q θ D t j y = a.digitBlock s c q θ D t j x := by
    unfold digitBlock
    rw [field]
  funext z
  let f := ({u | u = z} : Set (K → ℤ)).indicator (fun _ => (1:ℝ))
  have e (p : Law (K → ℤ)) : p.atom z = p.mean f := by
    unfold Law.atom Law.mean f
    exact sum_congr rfl fun i _ => by
      by_cases h : p.value i = z <;> simp [Set.indicator,h]
  rw [e,e,a.model_mean,a.model_mean,ep,value]
  exact Cell.fixed (q j) _ code _

theorem model_entropy :
    (a.model s c q θ D t j x).information = a.debit s c q θ D t x j := by
  let w := a.frames s c
  let r := w.currentRows q θ t x j
  have id (i : Fin r.size) : a.digitBlock s c q θ D t j x (r.value i) =
      (Natural.grid K).cell D ((2:ℝ)^t • w.field q x j (r.value i) -
        a.anchor s c q θ t x j) := by
    rw [a.residue]
    have hy : w.key q θ t x j (r.value i) = w.key q θ t x j (Rectangle.value q j x) :=
      Packet.part_known (q j) (w.key q θ t x j) (x j) i
    have e : (Reference.grid θ).cell t (w.field q x j (r.value i)) =
        (Reference.grid θ).cell t (a.location s c q j x) := (Prod.mk.inj hy).2
    change (fun k => (Reference.grid θ).cell (t+D) (w.field q x j (r.value i)) k -
      (2:ℤ)^D * (Reference.grid θ).cell t (w.field q x j (r.value i)) k) = _
    rw [e]
  exact congrArg (price r.mass) (funext id)

theorem model_forecast (f : (K → ℤ) → ℝ) :
    Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t)
      (fun y => f (a.residual s c q θ D t j y)) x =
      (a.model s c q θ D t j x).mean f := by
  let w := a.frames s c
  rw [Ledger.avg,Kernel.mean _ _ (w.history_live q θ t x),a.model_mean,w.shape]
  apply Rectangle.by_value
  intro y hy
  have same := w.same q θ (k := t) (x := x) (y := y) (by rw [w.shape]; exact hy)
  simp only [residual,digitBlock,Frames.field]
  unfold w at same
  rw [same]

theorem stable_model {y : Samples q}
    (hy : y ∈ ((a.frames s c).history q θ t).atPoint x) :
    (a.model s c q θ D t j y).atom = (a.model s c q θ D t j x).atom := by
  have e := (a.frames s c).same q θ hy
  exact a.model_atom s c q θ D t j x
    (by unfold Frames.field; rw [e]) (congrFun e j)
    (Prod.mk.inj (congrFun (show (a.frames s c).test q θ t y = _ from hy) j)).2

theorem prediction_mean :
    Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t)
      (a.prediction s c q θ D t j) x ≤ a.debit s c q θ D t x j := by
  let d := a.model s c q θ D t j x
  let f z := capped (limit K D) (d.atom z)
  have e : Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t)
      (a.prediction s c q θ D t j) x = d.mean f := by
    rw [show d.mean f = _ from (a.model_forecast s c q θ D t j x f).symm]
    apply Ledger.avg_equal _ ((a.frames s c).history_live q θ t x)
    intro y hy
    rw [prediction,a.stable_model s c q θ D t j x hy]
  rw [e,←a.model_entropy,Law.formula]
  change (∑ i, d.weight i * capped (limit K D) (d.atom (d.value i))) ≤
    ∑ i, d.weight i*bits (d.fiber i)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive i).le
  have eq : d.atom (d.value i) = d.fiber i := (d.fiber_sum i).symm
  rw [eq,capped,if_pos (d.fiber_positive i)]
  exact min_le_left _ _

end CutOverlaps.Dictionary.Layout

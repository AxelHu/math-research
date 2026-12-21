import CutOverlaps.RowExchange

/-! For a row we condition on all previous spellings and the current
multiplier. Both endpoints of its clock interval are then known. The
variable-depth observation is held still outside that interval. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Cells
variable (θ : K → Fin 3) (j : Fin m)

def past (b : ℕ) := label (fun x : Samples q =>
  fun i : {i : Fin m // i.val < b} => x i.val)

def marker (x : Samples q) := (a.frames s c).marks q x j

def prefixInfo := (past q j.val).pair (label (a.marker s c q j))

def rowTick (t : ℕ) (x : Samples q) :=
  max (a.tickAt s c q j.val x) (min t (a.tickAt s c q (j.val+1) x))

def clippedTag (t : ℕ) (x : Samples q) :=
  a.tag s c q θ j x (a.rowTick s c q j t x)

def rowInfo (t : ℕ) := (a.prefixInfo s c q j).pair (label (a.clippedTag s c q θ j t))

variable {a s c q θ j} {x y : Samples q}

theorem past_iff {b : ℕ} :
    y ∈ (past q b).atPoint x ↔ ∀ i : Fin m, i.val < b → y i = x i := by
  constructor
  · intro h i hi
    exact congrFun (show (fun i : {i : Fin m // i.val < b} => y i.val) =
      fun i : {i : Fin m // i.val < b} => x i.val from h) ⟨i,hi⟩
  intro h
  exact funext fun i : {i : Fin m // i.val < b} => h i.val i.property

theorem past_product {b : ℕ} (hb : b ≤ m) (h : y ∈ (past q b).atPoint x) :
    a.productAt s c q b y = a.productAt s c q b x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    let i : Fin m := ⟨b,hb⟩
    have hi : (a.frames s c).marks q y i = (a.frames s c).marks q x i := by
      unfold Frames.marks Rectangle.value
      rw [past_iff.mp h i (Nat.lt_succ_self _)]
    change a.productAt s c q (i.val+1) y = a.productAt s c q (i.val+1) x
    rw [product_succ,product_succ,hi]
    exact congrArg (· * _) (ih (by omega)
      (past_iff.mpr fun k hk => past_iff.mp h k (by omega)))

theorem prefix_clock (hy : y ∈ (a.prefixInfo s c q j).atPoint x) :
    a.tickAt s c q j.val y = a.tickAt s c q j.val x ∧
    a.tickAt s c q (j.val+1) y = a.tickAt s c q (j.val+1) x := by
  unfold tickAt
  rw [product_succ,product_succ,past_product j.isLt.le hy.1,
    show (a.frames s c).marks q y j = (a.frames s c).marks q x j from hy.2]
  exact ⟨rfl,rfl⟩

theorem prefix_tick (hy : y ∈ (a.prefixInfo s c q j).atPoint x) (t : ℕ) :
    a.rowTick s c q j t y = a.rowTick s c q j t x := by
  rw [rowTick,rowTick,(prefix_clock hy).1,(prefix_clock hy).2]

theorem prefix_current (hy : y ∈ (a.prefixInfo s c q j).atPoint x) (D t : ℕ) :
    a.current s c q y D t j ↔ a.current s c q x D t j := by
  rw [current,current,(prefix_clock hy).1,(prefix_clock hy).2]

theorem prefix_field (hy : y ∈ (a.prefixInfo s c q j).atPoint x) :
    (a.frames s c).field q y j = (a.frames s c).field q x j := by
  funext z
  exact congrArg (fun r : RatioMark K => r.act (a.relative s c j z))
    (past_product j.isLt.le hy.1)

theorem current.row_ticks {t D : ℕ} (h : a.current s c q x D t j) :
    a.rowTick s c q j t x = t ∧ a.rowTick s c q j (t+D) x = t+D := by
  unfold rowTick
  unfold current at h
  omega

theorem current.row_model {t D : ℕ} (h : a.current s c q x D t j)
    (hy : y ∈ (a.rowInfo s c q θ j t).atPoint x) :
    (a.model s c q θ D t j y).atom = (a.model s c q θ D t j x).atom := by
  apply a.model_atom s c q θ D t j x (prefix_field hy.1) hy.1.2
  have he : a.clippedTag s c q θ j t y = a.clippedTag s c q θ j t x := hy.2
  rwa [clippedTag,clippedTag,prefix_tick hy.1,h.row_ticks.1] at he

end CutOverlaps.Dictionary.Layout

import CutOverlaps.RatioMark

noncomputable section

/-! The ordered multiplier labels give the exact
prefix action. No commutativity is required. -/

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)

def before (u : Fin m → RatioMark K) (j : ℕ) := multiply id j (extend u)

theorem before_succ (u : Fin m → RatioMark K) (j : Fin m) :
    before u (j.val+1) = before u j.val * u j := by
  have eq : extend u j.val = u j := by
    simpa only [block,Nat.cast_zero,zero_add] using congrFun (read_extend u) j
  change before u j.val * extend u j.val = _
  rw [eq]

def mark (j : Fin m) (z : Path A) := multiply s (a.len j) z

def relative (j : Fin m) (z : Path A) := Affine.point (RatioMark.linear s) c (a.len j) z

def frames : Frames (Path A) (RatioMark K) K m where
  mark := a.mark s
  absolute u j z := (before u j.val).act (a.relative s c j z)
  start u j := (before u (j.val+1)).level
  stop u := (before u m).level

def view : View (a.frames s c) where
  relative := a.relative s c
  level u j := (before u j.val).level
  scale u j := (before u j.val).ratio
  act u j := (before u j.val).act
  between u j := (before u j.val).rounded
  similarity u j := (before u j.val).metric
  agree _ _ _ := rfl

theorem shift_read (x : Path A) (j : Fin m) :
    block 0 (a.len j) (shift (a.pos j.val) x) = a.part j x := by
  funext i
  simp [part,block,shift,add_comm]

variable [Nonempty A]

theorem part_eq (x : Path A) (j : Fin m) :
    block 0 (a.len j) (extend (a.part j x)) =
      block 0 (a.len j) (shift (a.pos j.val) x) := by
  rw [read_extend,a.shift_read]

end CutOverlaps.Dictionary.Layout

/-! The path and the finite tuple give the same
action, starting clock, and relative observation. -/

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer Lags

variable {A K : Type*} [Fintype K] [Nonempty A]
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)
    (s : A → RatioMark K) (c : A → Space K)

theorem translate (i : ℕ) (hi : i ∈ S) (z : Path A) :
    (a.view s c).relative (a.pick i) z =
      Affine.point (RatioMark.linear s) c n (extend (block 0 n z)) := by
  change Affine.point _ _ (a.len (a.pick i)) z = _
  rw [a.tested i hi]
  exact congrFun (multiply_depends (Affine.letter (RatioMark.linear s) c) n (read_extend (block 0 n z))).symm 0

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {p : Process A} (hp : p.Positive)

theorem marked (j : Fin m) (x : Path A) :
    (a.frames s c).marks (a.laws hp) (a.read hp x) j =
      multiply s (a.len j) (shift (a.pos j.val) x) := by
  change multiply s (a.len j) (Rectangle.value (a.laws hp) j (a.read hp x)) = _
  rw [a.value]
  exact multiply_depends s _ (a.part_eq x j)

theorem formed (j : ℕ) (hj : j ≤ m) (x : Path A) :
    before ((a.frames s c).marks (a.laws hp) (a.read hp x)) j =
      multiply s (a.pos j) x := by
  induction j with
  | zero => rw [a.zero]; rfl
  | succ j ih =>
    let i : Fin m := ⟨j,hj⟩
    rw [show a.pos (j+1) = a.pos j + a.len i from a.next i,
      multiply_add,←ih (by omega)]
    exact (before_succ _ i).trans (congrArg (_ * ·) (a.marked s c hp i x))

theorem clock (i : ℕ) (hi : i ∈ S) (x : Path A) :
    ((a.view s c).index (a.laws hp) (a.pick i) (a.read hp x):ℤ) =
      tick (RatioMark.timeOf s) x i := by
  change ((before ((a.frames s c).marks (a.laws hp) (a.read hp x))
    (a.pick i).val).level:ℤ) = _
  rw [a.formed s c hp _ (a.pick i).isLt.le,a.atTest i hi,RatioMark.stamp]

end CutOverlaps.Dictionary.Layout

/-! The path experiment is determined by the affine
letters, the stationary source and the layout. -/

open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)

def normalized := ∀ b, ‖c b‖ + (s b).ratio ≤ 1

theorem unit (norm : normalized s c) (n : ℕ) (x : Path A) :
    ‖Affine.point (RatioMark.linear s) c n x‖ ≤ 1 := by
  induction n generalizing x with
  | zero =>
    change ‖(0:Space K)‖ ≤ 1
    simp
  | succ n ih =>
    let z := Affine.point (RatioMark.linear s) c n (shift 1 x)
    have bound : ‖z‖ ≤ 1 := ih _
    have d : ‖(s (x 0)).act z‖ = (s (x 0)).ratio * ‖z‖ := by
      simpa only [map_zero,dist_zero_right] using (s (x 0)).metric z 0
    have one : ‖c (x 0) + (s (x 0)).act z‖ ≤ 1 := by
      have e := mul_le_mul_of_nonneg_left bound (s (x 0)).pos.le
      exact (norm_add_le _ _).trans (by rw [d]; linarith only [e,norm (x 0)])
    rw [Nat.add_comm,Affine.point,multiply_add]
    exact one

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

def survey (norm : normalized s c) :
    Survey p (RatioMark.linear s) c (RatioMark.timeOf s) n S where
  E := Path A
  L := RatioMark K
  m := m
  laws := a.laws hp
  joint := a.joint hp
  prob := inferInstance
  read := a.read hp
  source := a.source hp
  marginal := a.marginal hp
  frames := a.frames s c
  view := a.view s c
  pick := a.pick
  distinct := a.inj
  word _ := block 0 n
  reads _ := a.tested_value hp
  clock := a.clock s c hp
  relative := a.translate s c
  unit := by
    intro i hi z
    change dist (a.relative s c (a.pick i) _) 0 ≤ 1
    rw [dist_zero_right]
    exact unit s c norm _ _

end CutOverlaps.Dictionary.Layout

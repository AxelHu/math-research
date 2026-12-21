import CutOverlaps.InverseShortfall

/-! First crossing in the integer clock of the current spelling.
The endpoint is used as a fallback only if the level is not reached.
At every valid start it really is reached. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (j : Fin m)


def afterLetters (i : ℕ) (x : Samples q) := a.productAt s c q j.val x *
  multiply s i (Rectangle.value q j x)

def rowLevel (i : ℕ) (x : Samples q) := (a.afterLetters s c q j i x).level

theorem level_begin (x : Samples q) :
    a.rowLevel s c q j 0 x = a.tickAt s c q j.val x := by
  rw [rowLevel,afterLetters,show multiply s 0 (Rectangle.value q j x) = 1 from rfl,mul_one]
  rfl

theorem level_end (x : Samples q) :
    a.rowLevel s c q j (a.len j) x = a.tickAt s c q (j.val+1) x := by
  rw [tickAt,product_succ]
  rfl

def crosses (h : ℕ) (x : Samples q) (i : ℕ) :=
  a.len j ≤ i ∨ a.localTime s c q j h x ≤ a.rowLevel s c q j i x

theorem hits (h : ℕ) (x : Samples q) : ∃ i, a.crosses s c q j h x i :=
  ⟨a.len j,Or.inl le_rfl⟩

def crossing (h : ℕ) (x : Samples q) := Nat.find (a.hits s c q j h x)

theorem crossing_le (h : ℕ) (x : Samples q) : a.crossing s c q j h x ≤ a.len j :=
  Nat.find_min' (a.hits s c q j h x) (Or.inl le_rfl)

theorem crossing_mono {h u : ℕ} (le : h ≤ u) (x : Samples q) :
    a.crossing s c q j h x ≤ a.crossing s c q j u x := by
  apply Nat.find_min'
  rcases Nat.find_spec (a.hits s c q j u x) with valid|high
  · exact Or.inl valid
  exact Or.inr ((Nat.add_le_add_left le _).trans high)

theorem crossing_hit {h k : ℕ} {x : Samples q} (ok : a.activeRow s c q k j h x) :
    a.localTime s c q j h x ≤ a.rowLevel s c q j (a.crossing s c q j h x) x := by
  have e : a.crosses s c q j h x (a.crossing s c q j h x) := Nat.find_spec _
  rcases e with endp|high
  · rw [le_antisymm (a.crossing_le s c q j h x) endp,a.level_end]
    exact (Nat.le_add_right _ k).trans ok.2.le
  exact high

variable {s} (r : ClockRange s)

theorem row_jump (i : ℕ) (x : Samples q) :
    a.rowLevel s c q j (i+1) x ≤ a.rowLevel s c q j i x + ⌈r.hi⌉₊ := by
  let w := Rectangle.value q j x
  let v := a.afterLetters s c q j i x
  have e : a.afterLetters s c q j (i+1) x = v * s (w i) := by
    change _ * (multiply s i w * s (w i)) = _
    unfold v afterLetters
    exact (mul_assoc _ _ _).symm
  rw [rowLevel,e]
  change ⌈bits (v.ratio*(s (w i)).ratio)⌉₊ ≤ ⌈bits v.ratio⌉₊ + ⌈r.hi⌉₊
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_add]
  have d : bits (v.ratio*(s (w i)).ratio) = bits v.ratio + bits (s (w i)).ratio := by
    rw [bits,bits,bits,Real.log_mul v.pos.ne' (s (w i)).pos.ne']
    ring
  rw [d]
  exact add_le_add (Nat.le_ceil _) ((r.upper _).trans (Nat.le_ceil _))

theorem crossing_bound (h : ℕ) (x : Samples q) :
    a.rowLevel s c q j (a.crossing s c q j h x) x ≤ a.localTime s c q j h x + ⌈r.hi⌉₊ := by
  cases e : a.crossing s c q j h x with
  | zero => rw [a.level_begin,localTime]; omega
  | succ i =>
    have low : ¬ a.crosses s c q j h x i :=
      Nat.find_min (a.hits s c q j h x) (show i < a.crossing s c q j h x by omega)
    have b : a.rowLevel s c q j i x ≤ a.localTime s c q j h x :=
      le_of_not_ge (fun u => low (Or.inr u))
    exact (a.row_jump c q j r i x).trans (Nat.add_le_add_right b _)

end CutOverlaps.Dictionary.Layout

import CutOverlaps.CrossingClock

/-! Deterministic prefix cells are nested. At the first crossing,
the event of that position is itself known from the prefix there.
No stop-dependent read of the future is used. -/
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


def rowPrefix (i : ℕ) := (past q j.val).pair
  (label (fun x => block 0 i (Rectangle.value q j x)))

variable [Nonempty A] in
def ticket (h : ℕ) (x : Samples q) :=
  let i := a.crossing s c q j h x
  (i, extend (block 0 i (Rectangle.value q j x)))

variable {a s c q j} {x y : Samples q} {i l h : ℕ}

theorem prefix_nested (le : i ≤ l) : (rowPrefix q j l).refines (rowPrefix q j i) := by
  intro z w hw
  exact ⟨hw.1,Components.subword (show 0+i ≤ l by omega) hw.2⟩

theorem prefix_level (hy : y ∈ (rowPrefix q j i).atPoint x) :
    a.afterLetters s c q j i y = a.afterLetters s c q j i x := by
  rw [afterLetters,afterLetters,past_product j.isLt.le hy.1,multiply_depends s i
    (show block 0 i (Rectangle.value q j y) = block 0 i (Rectangle.value q j x) from hy.2)]

theorem prefix_start (hy : y ∈ (rowPrefix q j i).atPoint x) :
    a.localTime s c q j h y = a.localTime s c q j h x := by
  rw [localTime,localTime,tickAt,tickAt,past_product j.isLt.le hy.1]

theorem same_cross (hy : y ∈ (rowPrefix q j i).atPoint x)
    (e : a.crossing s c q j h x = i) :
    a.crossing s c q j h y = i := by
  have iff (u : ℕ) (le : u ≤ i) :
      a.crosses s c q j h y u ↔ a.crosses s c q j h x u := by
    rw [crosses,crosses,rowLevel,rowLevel,prefix_start hy,
      prefix_level (prefix_nested le x hy)]
  apply le_antisymm
  · apply Nat.find_min'
    refine (iff i le_rfl).mpr ?_
    rw [←e]
    exact Nat.find_spec _
  by_contra! bad
  have b : a.crosses s c q j h x (a.crossing s c q j h y) :=
    (iff _ bad.le).mp (Nat.find_spec _)
  have r : a.crossing s c q j h x ≤ a.crossing s c q j h y := Nat.find_min' _ b
  omega

variable [Nonempty A]

theorem ticket_iff (pastEq : y ∈ (past q j.val).atPoint x) :
    a.ticket s c q j h y = a.ticket s c q j h x ↔
      y ∈ (rowPrefix q j (a.crossing s c q j h x)).atPoint x := by
  constructor
  · intro e
    have z : a.crossing s c q j h y = a.crossing s c q j h x := (Prod.mk.inj e).1
    have eq := (Prod.mk.inj e).2
    rw [z] at eq
    have b := congrArg (block 0 (a.crossing s c q j h x)) eq
    rw [read_extend,read_extend] at b
    exact ⟨pastEq,b⟩
  intro e
  have z := same_cross e (show a.crossing s c q j h x = _ from rfl)
  dsimp only [ticket]
  rw [z]
  exact congrArg (fun w : Word A (a.crossing s c q j h x) => (a.crossing s c q j h x,extend w))
    (show block 0 _ (Rectangle.value q j y) = block 0 _ (Rectangle.value q j x) from e.2)

end CutOverlaps.Dictionary.Layout

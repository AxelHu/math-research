module
public import CommutingLifts.WordBoardsSpanning

/-!
# Separating the integral heights by the two root values
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open Polynomial GraphicCuts GraphicCuts.Shift

def depth : (n : ℕ) → Parents n → Labels n → ℕ
  | 0, _, _ => 0
  | n+1, t, none => depth n t.2 t.1 + 1
  | n+1, t, some i => depth n t.2 i

def potential (n : ℕ) (t : Parents n) (i : Labels n) : ℤ := depth n t i

def linked : (n : ℕ) → Parents n → Bounds (Labels n) → Prop
  | 0, _, _ => True
  | n+1, t, d => d (some t.1) none = 1 ∧ d none (some t.1) = 0 ∧
      linked n t.2 (fun i j => d (some i) (some j))

def walk : (n : ℕ) → Parents n → (Labels n → ℤ) → Prop
  | 0, _, x => x () = 0
  | n+1, t, x => (x none = x (some t.1) + 1 ∨ x none = x (some t.1)) ∧
      walk n t.2 (suffix x)

theorem steps (n : ℕ) (t : Parents n) (d : Bounds (Labels n)) (x : Labels n → ℤ)
    (h : linked n t d) (hx : Points n d x) : walk n t x := by
  induction n with
  | zero => exact hx.2
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := h
    have a := hx.1 (some t.1) none
    have b := hx.1 none (some t.1)
    exact ⟨by omega,ih _ _ _ hc ⟨fun i j => hx.1 (some i) (some j),hx.2⟩⟩

theorem limits (n : ℕ) (t : Parents n) (x : Labels n → ℤ) (hx : walk n t x)
    (i : Labels n) : 0 ≤ x i ∧ x i ≤ depth n t i := by
  induction n with
  | zero =>
    cases i
    rw [depth, show x () = 0 from hx]
    simp
  | succ n ih =>
    cases i with
    | none =>
      have a := ih _ _ hx.2 t.1
      have b := hx.1
      rw [depth]
      simp only [suffix] at a
      omega
    | some i => exact ih _ _ hx.2 i

variable {K : Type*}

def colour (u v : K) : (n : ℕ) → Parents n → (Labels n → ℤ) → Coordinates n → K
  | 0, _, _, i => i.elim
  | _n+1, t, x, none => if x none = x (some t.1) + 1 then u else v
  | n+1, t, x, some i => colour u v n t.2 (suffix x) i

theorem colour_values (u v : K) (n : ℕ) (t : Parents n) (x : Labels n → ℤ)
    (i : Coordinates n) : colour u v n t x i = u ∨ colour u v n t x i = v := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | none => rw [colour]; split <;> simp
    | some i => exact ih _ _ i

theorem distinguish {u v : K} (e : u ≠ v) (n : ℕ) (t : Parents n) (x y : Labels n → ℤ)
    (hx : walk n t x) (hy : walk n t y)
    (h : colour u v n t x = colour u v n t y) : x = y := by
  induction n with
  | zero =>
    funext i
    cases i
    exact Eq.trans hx (Eq.symm hy)
  | succ n ih =>
    have a : suffix x = suffix y :=
      ih t.2 _ _ hx.2 hy.2 (funext fun i => congrFun h (some i))
    have b : x (some t.1) = y (some t.1) := congrFun a _
    funext i
    cases i with
    | some i => exact congrFun a i
    | none =>
      have c := congrFun h none
      rw [colour, colour] at c
      have := hx.1
      have := hy.1
      split_ifs at c <;> first | omega | exact (e c).elim | exact (e c.symm).elim

end WordBoards

end
end CommutingLifts

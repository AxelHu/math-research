module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Logic.Function.Iterate

/-!
# Rotation decrease and a well-founded measure for periodic refinement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cyclic

open Function

/-- Extend the period equation for the coordinates of retained steps
to negative, as well as positive, turns. -/
lemma period_turns {c : ℤ → ℤ} {l width : ℤ}
    (per : ∀ i, c (i + l) = c i + width) (i t : ℤ) :
    c (i + t * l) = c i + t * width := by
  induction t using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [add_mul, one_mul, ← add_assoc, per, ih]
    ring
  | pred j ih =>
    have step := per (i + (-(j : ℤ) - 1) * l)
    rw [show i + (-(j : ℤ) - 1) * l + l = i + -(j : ℤ) * l by ring, ih] at step
    linarith only [step]

lemma iterate_bound {h c : ℤ → ℤ} {b : ℤ}
    (step : ∀ i, c (h i) ≤ c i + b) (i : ℤ) (m : ℕ) :
    c ((h^[m]) i) ≤ c i + m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (step _).trans (add_le_add_left ih _)

/-- A cycle of the new bound has strictly smaller rotation. Positions
are measured on the refined grid before the zero steps are omitted. -/
theorem rotation_drop {h c : ℤ → ℤ} {p l i t : ℤ} {k m q : ℕ}
    (hm : 0 < m) (hq : 0 < q)
    (per : ∀ j, c (j + l) = c j + (m : ℤ) * k)
    (step : ∀ j, c (h j) ≤ c j + ((m : ℤ) * p - 1))
    (cycle : (h^[q]) i = i + t * l) :
    t * k < p * q := by
  have b := iterate_bound step i q
  rw [cycle, period_turns per] at b
  have mq : (0 : ℤ) < m := by exact_mod_cast hm
  have pq : (0 : ℤ) < q := by exact_mod_cast hq
  apply lt_of_mul_lt_mul_left _ mq.le
  linarith

/-- A rotation with denominator at most the rank and bounded below by
the negative Newton slope. Representatives need not be reduced. -/
structure Rotation (n d e : ℕ) where
  p : ℤ
  k : ℕ
  positive : 0 < k
  bound : k ≤ n
  lower : 0 ≤ (d : ℤ) * k + (e : ℤ) * p

namespace Rotation

variable {n d e : ℕ}

def lowerThan (u v : Rotation n d e) : Prop := u.p * v.k < v.p * u.k

def level (u : Rotation n d e) : ℤ :=
  (d : ℤ) * n.factorial + (e : ℤ) * u.p * ((n.factorial : ℤ) / u.k)

theorem level_scale (u : Rotation n d e) :
    (u.k : ℤ) * u.level =
    (n.factorial : ℤ) * ((d : ℤ) * u.k + (e : ℤ) * u.p) := by
  have dvd := Int.ofNat_dvd.mpr (Nat.dvd_factorial u.positive u.bound)
  unfold level
  rw [mul_add, mul_left_comm (u.k : ℤ) (e * u.p), Int.mul_ediv_cancel' dvd]
  ring

theorem level_nonneg (u : Rotation n d e) : 0 ≤ u.level := by
  have k : (0 : ℤ) < u.k := by exact_mod_cast u.positive
  apply nonneg_of_mul_nonneg_right _ k
  rw [level_scale]
  exact mul_nonneg (Int.natCast_nonneg _) u.lower

theorem level_lt (he : 0 < e) {u v : Rotation n d e} (h : lowerThan u v) :
    u.level.toNat < v.level.toNat := by
  have epos : (0 : ℤ) < e := by exact_mod_cast he
  have p := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h epos)
    (show (0 : ℤ) < n.factorial by exact_mod_cast Nat.factorial_pos n)
  have c : u.level < v.level := by
    have k : (0 : ℤ) < u.k := by exact_mod_cast u.positive
    have l : (0 : ℤ) < v.k := by exact_mod_cast v.positive
    apply lt_of_mul_lt_mul_left _ (mul_pos k l).le
    have ul := congrArg (fun x : ℤ => v.k * x) u.level_scale
    have vl := congrArg (fun x : ℤ => u.k * x) v.level_scale
    linarith only [p, ul, vl]
  exact (Int.toNat_lt_toNat (u.level_nonneg.trans_lt c)).mpr c

theorem wellFounded (n d : ℕ) {e : ℕ} (he : 0 < e) :
    WellFounded (lowerThan (n := n) (d := d) (e := e)) :=
  (measure (fun u : Rotation n d e => u.level.toNat)).wf.mono
    (fun _ _ h => level_lt he h)

end Rotation

end Cyclic

end
end CommutingLifts

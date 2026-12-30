module
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independence of affine row equations with a nontrivial branch period
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Function Finset

namespace PivotRows

variable {K : Type*} [Field K]

lemma period_add {α : Type*} {f : ℤ → α} {m n : ℤ}
    (h : Periodic f m) (g : Periodic f n) : Periodic f (m + n) := by
  intro i
  rw [← add_assoc, g, h]

/-- Invariance by the leading shift on the residues of a branch implies
invariance by any shift divisible by the branch count. -/
lemma branch_period {b p d : ℕ} (cop : p.Coprime d)
    {α : Type*} {f : ℤ → α} (h : Periodic f ((b : ℤ) * p))
    (g : Periodic f ((b : ℤ) * d)) {k : ℤ} (hk : (b : ℤ) ∣ k) :
    Periodic f k := by
  obtain ⟨c, rfl⟩ := hk
  have hb := Nat.gcd_eq_gcd_ab p d
  rw [cop.gcd_eq_one, Nat.cast_one] at hb
  have ident : (b : ℤ) = p.gcdA d * (b * (p : ℤ)) + p.gcdB d * (b * (d : ℤ)) := by
    calc
      _ = (b : ℤ) * 1 := by ring
      _ = _ := by rw [hb]; ring
  have step : Periodic f (b : ℤ) := by
    rw [ident]
    exact period_add (h.int_mul _) (g.int_mul _)
  rw [mul_comm]
  exact step.int_mul c

lemma drift {f : ℤ → ℤ} {m l : ℤ} (h : ∀ i, f (i + m) = f i + l)
    (i : ℤ) (k : ℕ) : f (i + k * m) = f i + k * l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]
    ring

lemma no_descent {f : ℤ → ℤ} {m k : ℕ} {l : ℤ}
    (hl : 0 < l) (hm : 0 < m) (dr : ∀ i, f (i + m) = f i + l)
    {P : ℤ → Prop} (per : Periodic P (k : ℤ))
    (drop : ∀ i, P i → f (i + k) < f i) (i : ℤ) : ¬ P i := by
  intro hi
  have lt : f (i + m * (k : ℤ)) < f i := by
    suffices ∀ r : ℕ, 0 < r → f (i + r * (k : ℤ)) < f i from this m hm
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro _
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have h := drop (i + r * (k : ℤ)) (by rw [per.nat_mul r]; exact hi)
      by_cases hr : r = 0
      · simpa [hr] using h
      · exact h.trans (ih (by omega))
  rw [mul_comm, drift dr] at lt
  have hn : 0 ≤ (k : ℤ) * l := mul_nonneg (by omega) hl.le
  omega

/-- A dependence of the rows at a given height, extended by zero on
the missing edges, would be a periodic solution of this recurrence.
A full orbit forces equality of leading coefficients to the p-th power.
Within one branch the positive drift of the flags excludes that orbit. -/
theorem no_relation {b p d k : ℕ} {l : ℤ} (hm : 0 < b * p)
    (cop : p.Coprime d) (hl : 0 < l)
    (c : ℤ → K) (cp : Periodic c (b : ℤ)) (nz : ∀ i, c i ≠ 0)
    (sep : ∀ i j, c i ^ p = c j ^ p → (b : ℤ) ∣ j - i)
    (f : ℤ → ℤ) (dr : ∀ i, f (i + (b * p : ℕ)) = f i + l)
    (u : ℤ → K) (up : Periodic u ((b : ℤ) * p))
    (drop : ∀ i, u i ≠ 0 → f (i + k) < f i)
    (edge : ∀ i, c (i + k) * u (i + (b : ℤ) * d) = c i * u i) :
    ∀ i, u i = 0 := by
  let n : ℤ := (b : ℤ) * d
  have cn : Periodic c n := by
    unfold n
    rw [mul_comm]
    exact cp.nat_mul d
  have pn : Periodic (fun i => u i ≠ 0) n := by
    intro i
    apply propext
    change u (i + (b : ℤ) * d) ≠ 0 ↔ u i ≠ 0
    have e := congrArg (fun a : K => a ≠ 0) (edge i)
    simpa [mul_eq_zero, nz] using iff_of_eq e
  intro i
  by_contra hi
  have iter : ∀ r : ℕ, c (i + k) ^ r * u (i + r * n) = c i ^ r * u i := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have e := edge (i + r * n)
      change c (i + r * n + k) * u (i + r * n + n) = c (i + r * n) * u (i + r * n) at e
      rw [add_right_comm i _ (k : ℤ), cn.nat_mul r, cn.nat_mul r] at e
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ, mul_assoc, e]
      rw [mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  have e := iter p
  rw [show (p : ℤ) * n = (d : ℤ) * ((b : ℤ) * p) by unfold n; ring,
      up.nat_mul d] at e
  have hk := sep i (i + k) (mul_right_cancel₀ hi e.symm)
  rw [add_sub_cancel_left] at hk
  have pm : Periodic (fun a => u a ≠ 0) ((b : ℤ) * p) := by
    intro j
    exact congrArg (fun a : K => a ≠ 0) (up j)
  exact no_descent hl hm dr (branch_period cop pm pn hk) drop i hi

/-- At height k the row indexed by i has two entries. For a loop the
two entries are in the same column, with their actual coefficients. -/
def row {m : ℕ} (C : ZMod m → K) (k n : ℕ) (i j : ZMod m) : K :=
  (if i = j then C (i + k) else 0) - (if i = j - n then C i else 0)

lemma transpose_rows {m : ℕ} [NeZero m] (C : ZMod m → K) (k n : ℕ)
    (u : ZMod m → K) (h : ∑ i, u i • row C k n i = 0) (j : ZMod m) :
    C (j + k) * u j = C (j - n) * u (j - n) := by
  have e := congrFun h j
  rw [Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul, row, mul_sub, mul_ite,
    mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at e
  rw [mul_comm, mul_comm (C (j - n))]
  exact sub_eq_zero.mp e

theorem independent {b p d k : ℕ} {l : ℤ} [NeZero (b * p)]
    (cop : p.Coprime d) (hl : 0 < l)
    (C : ZMod (b * p) → K)
    (cp : Periodic (fun i : ℤ => C i) (b : ℤ))
    (nz : ∀ i, C i ≠ 0)
    (sep : ∀ i j : ℤ, C i ^ p = C j ^ p → (b : ℤ) ∣ j - i)
    (f : ℤ → ℤ) (dr : ∀ i, f (i + (b * p : ℕ)) = f i + l)
    (E : Finset (ZMod (b * p)))
    (present : ∀ i : ℤ, (i : ZMod (b*p)) ∈ E → f (i + k) < f i) :
    LinearIndependent K (fun i : E => row C k (b*d) i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let u := fun i => if h : i ∈ E then g ⟨i, h⟩ else 0
  have hz : ∑ i, u i • row C k (b * d) i = 0 := by
    rw [← sum_subset (subset_univ E) (fun i _ hi => by simp [u, hi]),
        sum_subtype (p := fun i => i ∈ E) (F := inferInstanceAs (Fintype ↥E)) E (fun _ => Iff.rfl)]
    simpa [u] using hg
  let w := fun i : ℤ => u i
  have up : Periodic w ((b : ℤ) * p) := by
    intro i
    unfold w
    rw [← Nat.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have edge : ∀ i : ℤ, C ((i + k : ℤ) : ZMod (b*p)) * w (i + (b : ℤ)*d) = C i * w i := by
    intro i
    have h := transpose_rows C k (b*d) u hz ((i + (b : ℤ)*d : ℤ) : ZMod (b*p))
    have hn := cp.nat_mul d (i + k)
    rw [mul_comm (d : ℤ), add_right_comm] at hn
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      add_sub_cancel_right] at hn h
    unfold w
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hn] using h
  have drop : ∀ i, w i ≠ 0 → f (i + k) < f i := by
    intro i hi
    apply present i
    by_contra h
    exact hi (by simp [w, u, h])
  have hu := no_relation (Nat.pos_of_ne_zero (NeZero.ne (b * p))) cop hl
    (fun i : ℤ => C i) cp (fun _ => nz _) sep f dr w up drop edge
  intro i
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective i.val
  simpa [w, hj, u] using hu j

end PivotRows

end Shift

end
end CommutingLifts

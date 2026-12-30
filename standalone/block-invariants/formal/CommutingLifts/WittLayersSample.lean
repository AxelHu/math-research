module
public import CommutingLifts.WittLayersCharacter
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Odd-degree observations of a high power of the relative groups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

/-- Q is the product of the exponents, P a power of p at least Q.
Only the factors not dividing P have positive weights at this depth. -/
def eligible (Q P q : ℕ) : Prop :=
  1 < q ∧ q ∣ Q ∧ ¬q ∣ P

def slots (P q : ℕ) : Finset ℕ :=
  {z ∈ range (q + 1) | z = 0 ∨ ¬q ∣ P * z}

def inc (z : ℕ) : ℕ := if z = 0 then 0 else 1

def cost (P q z : ℕ) : ℕ := P * z / q

/-- Sum a terminal statistic on pairs (support size, total floor).
A zero coordinate is the absent variable. -/
def tally (P : ℕ) : List ℕ → (ℕ → ℕ → ℕ) → ℕ
  | [], f => f 0 0
  | q :: l, f =>
      ∑ z ∈ slots P q, tally P l (fun s d => f (s + inc z) (d + cost P q z))

/-- At degree 2a+1 the r-1 freely chosen shifts have even total
at most twice the unused floor budget. -/
def odd (a r d : ℕ) : ℕ :=
  if r = 0 ∨ a < d then 0 else
    ∑ i ∈ range (a - d + 1), (r - 1).choose (2 * i)

def reading (P : ℕ) (l : List ℕ) (q : ℕ) : ℕ :=
  tally P l (odd (P / q))

theorem perm {l m : List ℕ} (h : l.Perm m) (P : ℕ) (f : ℕ → ℕ → ℕ) :
    tally P l f = tally P m f := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih =>
    rw [tally, tally]
    exact sum_congr rfl fun _ _ => ih _
  | swap x y l =>
    simp only [tally]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    ext s d
    simp [add_assoc, add_comm, add_left_comm]
  | trans _ _ h k => exact (h f).trans (k f)

variable {P Q x y : ℕ}

theorem separation (hu : 0 < Q) (hP : Q ≤ P)
    (hx : x ∣ Q) (hy : y ∣ Q) (hp : 0 < x) (hxy : x < y) :
    P / y < P / x := by
  have hpos := Nat.div_pos (Nat.le_of_dvd hu hx) hp
  have hlt : Q / y < Q / x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    rw [Nat.div_mul_cancel hy]
    calc
      Q = Q / x * x := (Nat.div_mul_cancel hx).symm
      _ < Q / x * y := Nat.mul_lt_mul_of_pos_left hxy hpos
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hP
  rw [Nat.add_div_of_dvd_right hy, Nat.add_div_of_dvd_right hx]
  exact Nat.add_lt_add_of_lt_of_le hlt (Nat.div_le_div_left hxy.le hp)

theorem unit_le {q z : ℕ} (hz : 0 < z) :
    P / q ≤ cost P q z := by
  apply Nat.div_le_div_right
  simpa using Nat.mul_le_mul_left P hz

theorem unit_lt {q z : ℕ} (hq : 0 < q) (hq' : q ≤ P) (hz : 1 < z) :
    P / q < cost P q z := by
  apply (Nat.le_div_iff_mul_le hq).2
  rw [Nat.succ_mul]
  calc
    P / q * q + q ≤ P + P := Nat.add_le_add (Nat.div_mul_le_self _ _) hq'
    _ = P * 2 := (mul_two _).symm
    _ ≤ P * z := Nat.mul_le_mul_left P hz

theorem zero_slot (P q : ℕ) : 0 ∈ slots P q := by simp [slots]

theorem no_cost {l : List ℕ} (hu : 0 < Q) (hP : Q ≤ P)
    (hl : ∀ q ∈ l, eligible Q P q) {f : ℕ → ℕ → ℕ}
    (hf : ∀ s d, 0 < d → f s d = 0) :
    tally P l f = f 0 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih =>
    have hq := hl q (by simp)
    have hqp := Nat.div_pos ((Nat.le_of_dvd hu hq.2.1).trans hP) (by have := hq.1; omega)
    have hl' : ∀ r ∈ l, eligible Q P r := fun r hr => hl r (by simp [hr])
    rw [tally, sum_eq_single_of_mem 0 (zero_slot _ _)]
    · simpa [inc, cost] using ih hl' hf
    intro z _ hz
    have hpos := hqp.trans_le (unit_le (Nat.pos_of_ne_zero hz))
    rw [ih hl' (by intro s d hd; apply hf; omega)]
    apply hf
    omega

end Sample

end WittLayers

end
end CommutingLifts

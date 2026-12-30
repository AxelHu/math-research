module

public import OrderedPowers.Digits
public import OrderedPhases.Stage
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A balanced vector of nonzero digit mass

There are three blocks of p columns. All columns in a block share one
low digit. The high digits differ by the common sum of the low digits.
The witness consists of four lists indexed by the prime field. Only the
first list has nonzero low-digit sum.
-/

namespace OrderedPhases.Defect.Digits

variable {p : ℕ} {Y : Type} [CommGroup Y] (v : Digits p Y)

def total (x : Fin 3 → Y) : ZMod p := ∑ i, v.low (x i)

theorem shift_zero : v.shift 0 = 1 := by
  have h := v.shift_add 0 0
  rw [zero_add] at h
  exact left_eq_mul.mp h

theorem total_mul (x y : Fin 3 → Y) : v.total (x * y) = v.total x + v.total y := by
  simp only [total, Pi.mul_apply, v.low_mul, Finset.sum_add_distrib]

/-- The three blocks, with one slope parameter per column. -/
def readout (j : Fin 3 × ZMod p) : (Fin 3 → Y) →* Y where
  toFun x := x j.1 * v.shift (j.2 * v.total x)
  map_one' := by
    have ht : v.total 1 = 0 := by
      have h := v.total_mul 1 1
      rw [one_mul] at h
      exact left_eq_add.mp h
    rw [ht, mul_zero, v.shift_zero, mul_one]
    rfl
  map_mul' x y := by
    rw [v.total_mul, mul_add, v.shift_add, Pi.mul_apply, mul_mul_mul_comm]

theorem readout_low (i : Fin 3) (a : ZMod p) (x : Fin 3 → Y) :
    v.low (v.readout (i,a) x) = v.low (x i) :=
  v.low_shift _ _

theorem readout_high (i : Fin 3) (a : ZMod p) (x : Fin 3 → Y) :
    v.high (v.readout (i,a) x) = v.high (x i) + a * v.total x :=
  v.high_shift _ _

theorem readout_surjective (j : Fin 3 × ZMod p) :
    Function.Surjective (v.readout j) := by
  rintro y
  let x := y * v.shift (-(j.2 * v.low y))
  let o := v.pair 0 0
  refine ⟨fun i => if i = j.1 then x else o, ?_⟩
  have ht : v.total (fun i => if i = j.1 then x else o) = v.low y := by
    rw [total, Finset.sum_eq_single j.1]
    · simp only [ite_true, x, v.low_shift]
    · intro b _ hb
      simp only [ite_eq_right hb, o, v.low_pair]
    · simp
  change (if j.1 = j.1 then x else o) * v.shift (j.2 * v.total _) = y
  rw [ite_eq_left rfl, ht]
  simp only [x, mul_assoc, ← v.shift_add, neg_add_cancel, v.shift_zero, mul_one]

def first (t : ZMod p) : Fin 3 → Y := ![v.pair 1 t, v.pair 0 t, v.pair 0 t]
def second (t : ZMod p) : Fin 3 → Y := ![v.pair 0 0, v.pair t 0, v.pair (-t) 0]
def third (t : ZMod p) : Fin 3 → Y := ![v.pair 1 t, v.pair t 0, v.pair (-1-t) 0]
def fourth (t : ZMod p) : Fin 3 → Y := ![v.pair 0 0, v.pair 0 t, v.pair 0 t]

@[simp] theorem total_first (t : ZMod p) : v.total (v.first t) = 1 := by
  simp [total, first, Fin.sum_univ_three, v.low_pair]

@[simp] theorem total_second (t : ZMod p) : v.total (v.second t) = 0 := by
  simp [total, second, Fin.sum_univ_three, v.low_pair]

@[simp] theorem total_third (t : ZMod p) : v.total (v.third t) = 0 := by
  simp [total, third, Fin.sum_univ_three, v.low_pair]

@[simp] theorem total_fourth (t : ZMod p) : v.total (v.fourth t) = 0 := by
  simp [total, fourth, Fin.sum_univ_three, v.low_pair]

theorem first_read (i : Fin 3) (a t : ZMod p) :
    v.readout (i,a) (v.first t) = v.first (t+a) i := by
  change v.first t i * v.shift (a * v.total (v.first t)) = _
  rw [v.total_first, mul_one]
  fin_cases i <;> simp [first, v.pair_shift]

theorem fixed_read (i : Fin 3) (a : ZMod p) (x : Fin 3 → Y) (h : v.total x = 0) :
    v.readout (i,a) x = x i := by
  change x i * v.shift (a * v.total x) = _
  rw [h, mul_zero, v.shift_zero, mul_one]

variable [Fact p.Prime]

theorem column_sum {A : Type*} [AddCommGroup A] (j : Fin 3 × ZMod p) (φ : Y → A) :
    (∑ t, φ (v.readout j (v.first t))) + (∑ t, φ (v.readout j (v.second t))) =
    (∑ t, φ (v.readout j (v.third t))) + (∑ t, φ (v.readout j (v.fourth t))) := by
  obtain ⟨i,a⟩ := j
  simp only [v.first_read, v.fixed_read i a _ (v.total_second _),
    v.fixed_read i a _ (v.total_third _), v.fixed_read i a _ (v.total_fourth _)]
  have hfirst : (∑ t, φ (v.first (t+a) i)) = ∑ t, φ (v.first t i) :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  rw [hfirst]
  have hlast : (∑ t, φ (v.pair (-1-t) 0)) = ∑ t, φ (v.pair (-t) 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun t => by
      change φ (v.pair (-1-t) 0) = φ (v.pair (-(t+1)) 0)
      rw [neg_add_rev, sub_eq_add_neg])
  fin_cases i
  · rfl
  · exact add_comm _ _
  · change (∑ t, φ (v.pair 0 t)) + (∑ t, φ (v.pair (-t) 0)) =
       (∑ t, φ (v.pair (-1-t) 0)) + (∑ t, φ (v.pair 0 t))
    rw [hlast, add_comm]

end OrderedPhases.Defect.Digits

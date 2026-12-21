import PhaseScales.SevenFull
import PhaseDetection.MDSProbe

/-!
# Five explicit frames at the common readout (1,1)

All vectors below are integral and have value nine at the anchor.
Dividing by nine therefore normalizes them at every allowed prime.
The first four frames yield responses proportional to 1+z and 1-z.
The last two separate the middle cross term.
-/

namespace PhaseScales.Seven

open Matrix Finset PhaseDetection PhaseDetection.MDS PhaseDetection.Glue

def zeros : Fin 5 → Finset (Fin 7) :=
  ![{0,1,3}, {0,1,6}, {0,3,4}, {0,3,5}, {0,4,6}]

def left : Fin 5 → Fin 4 → ℤ :=
  ![![0,18,-9,0], ![0,3,6,0], ![0,-18,45,-18], ![0,12,0,-3], ![0,-3,0,12]]

def right : Fin 5 → Fin 4 → ℤ :=
  ![![-2,-1,8,4], ![-12,24,3,-6], ![2,5,2,0], ![-3,0,12,0], ![12,0,-3,0]]

def atSite (j : Fin 7) (v : Fin 4 → ℤ) : ℤ := ∑ r, coeff j r * v r

private theorem certificate (i : Fin 5) :
    (zeros i).card + 1 = 4 ∧ 2 ∉ zeros i ∧
    atSite 2 (left i) = 9 ∧ atSite 2 (right i) = 9 ∧
    (∀ j ∈ zeros i, atSite j (left i) = 0) ∧
    (∀ j, j ≠ 2 → j ∉ zeros i → atSite j (right i) = 0) := by
  fin_cases i <;> decide

variable {p : ℕ} [Fact p.Prime]

theorem small_ne (hp : 5 < p) {a : ℕ} (ha : 0 < a) (hb : a ≤ 5) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  exact (Nat.not_le.mpr (hb.trans_lt hp)) (Nat.le_of_dvd ha hd)

theorem nine_ne (hp : 5 < p) : (9 : ZMod p) ≠ 0 := by
  have h : (3 : ZMod p) ≠ 0 := by
    simpa using small_ne hp (a := 3) (by decide) (by decide)
  rw [show (9 : ZMod p) = 3 * 3 by ring]
  exact mul_ne_zero h h

noncomputable def unitVector (p : ℕ) [Fact p.Prime] (v : Fin 4 → ℤ) : Cubic p :=
  fun r => (v r : ZMod p) / 9

theorem unitVector_apply (j : Fin 7) (v : Fin 4 → ℤ) :
    readout p j (unitVector p v) = (atSite j v : ZMod p) / 9 := by
  rw [readout_apply, atSite, Int.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul, unitVector, mul_div_assoc]

noncomputable def sample (hp : 5 < p) (i : Fin 5) : Frame (readout p) 4 2 where
  U := zeros i
  size := (certificate i).1
  miss := (certificate i).2.1
  a := unitVector p (left i)
  b := unitVector p (right i)
  ua := by
    rw [unitVector_apply, (certificate i).2.2.1]
    norm_num [div_self (nine_ne hp)]
  ub := by
    rw [unitVector_apply, (certificate i).2.2.2.1]
    norm_num [div_self (nine_ne hp)]
  za := by
    intro j hj
    rw [unitVector_apply, (certificate i).2.2.2.2.1 j hj, Int.cast_zero, zero_div]
  zb := by
    intro j hn hj
    rw [unitVector_apply, (certificate i).2.2.2.2.2 j hn hj, Int.cast_zero, zero_div]

end PhaseScales.Seven

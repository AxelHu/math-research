module
public import CommutingLifts.PetersonJetsDetect
public import CommutingLifts.PetersonJetsStrict
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Range

/-!
# The semisimple five-step count and the alternating excess
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Five

/-- The constant term for steps 0 and the six roots, in two simple coordinates. -/
def walks : ℕ → ℤ → ℤ → ℕ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | n+1, i, j =>
    walks n i j + walks n (i+1) j + walks n (i-1) j +
    walks n i (j+1) + walks n i (j-1) + walks n (i+1) (j-1) + walks n (i-1) (j+1)

set_option maxHeartbeats 1000000 in
theorem return_counts :
    walks 1 0 0 = 1 ∧ walks 2 0 0 = 7 ∧ walks 3 0 0 = 31 ∧
    walks 4 0 0 = 175 ∧ walks 5 0 0 = 991 := by
  decide +kernel

def weight : Fin 7 → ℤ × ℤ :=
  ![(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)]

def missing : Finset (Fin 7 × Fin 7) :=
  univ.filter (fun p => p.1 < p.2 ∧ weight p.1 + weight p.2 = 0)

theorem opposite_pairs : missing = {(1,2), (3,4), (5,6)} := by
  decide +kernel

theorem three : missing.card = 3 := by
  rw [opposite_pairs]
  decide

/-- The complement contributes at least its distinct-eigenvalue dimension
by semicontinuity. The inequality on this summand is isolated from the
independent linear algebra calculation on the alternating summand. -/
theorem excess {S : Type*} [CommRing S] [Algebra ℚ S]
    (p q : S) (b : Module.Basis (Fin 7) ℚ S)
    (hb : ⇑b = ![1, p, p ^ 2, p ^ 3, p ^ 4, q, p * q])
    (hp : p ^ 5 = 0) (hpq : p ^ 2 * q = 0) (hq : q * q = (-1 / 3 : ℚ) • p ^ 4)
    (others : ℕ) (h : walks 5 0 0 ≤ others + missing.card) :
    992 ≤ others + Module.finrank ℚ (Seven.alternatingKernel p q) := by
  have ha := Seven.four p q b hb hp hpq hq
  rw [return_counts.2.2.2.2, three] at h
  omega

end Five

end PetersonJets

end
end CommutingLifts

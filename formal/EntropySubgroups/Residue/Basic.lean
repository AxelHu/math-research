import EntropySubgroups.Section.Basic
import EntropyIncrements.Countable.Truncation
import Mathlib.Data.ZMod.Basic
import EntropySubgroups.Theta.Basic

/-!
# The discrete Gaussian reduced modulo a positive integer

We group all integer labels of the same residue before taking the natural
logarithm. The finite-alphabet entropy agrees with the entropy computed on
the full countable label space.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups.Residue

open Theta

variable (p : ℕ) [NeZero p] {s : ℝ}

/-- Mass of one residue class of the Gaussian on the integers. -/
def mass (s : ℝ) (a : ZMod p) : ℝ :=
  ∑' z : ℤ, if (z : ZMod p) = a then law s z else 0

/-- Shannon entropy in nats after reduction modulo `p`. -/
def h (s : ℝ) : ℝ := Section.H (mass p s)

omit [NeZero p] in
theorem mass_summable (hs : 0 < s) (a : ZMod p) :
    Summable (fun z : ℤ => if (z : ZMod p) = a then law s z else 0) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (law_hasSum hs).summable
  · split <;> simp [(law_pos hs z).le]
  · split <;> simp [(law_pos hs z).le]

theorem mass_pos (hs : 0 < s) (a : ZMod p) : 0 < mass p s a := by
  refine (mass_summable p hs a).tsum_pos (fun z => ?_) (a.val : ℤ) ?_
  · split <;> simp [(law_pos hs z).le]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val, if_pos rfl]
    exact law_pos hs _

/-- Testing a finite function against the reduced distribution. -/
theorem mass_test (hs : 0 < s) (F : ZMod p → ℝ) :
    (∑ a, mass p s a * F a) = ∑' z : ℤ, law s z * F z := by
  have hsum (a : ZMod p) (_ : a ∈ univ) := (mass_summable p hs a).mul_right (F a)
  simp only [mass, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun z => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem mass_isLaw (hs : 0 < s) : Section.IsLaw (mass p s) := by
  refine ⟨fun a => (mass_pos p hs a).le, ?_⟩
  simpa only [mul_one, law_sum hs] using mass_test p hs (fun _ => 1)

theorem h_eq_countableEntropy (hs : 0 < s) :
    h p s = countableEntropy (law s) (fun z : ℤ => (z : ZMod p)) := by
  rw [h, Section.H, mass_test p hs (fun a => -log (mass p s a))]
  refine tsum_congr fun z => ?_
  unfold countableAtom mass
  congr 3
  exact tsum_congr fun y => by by_cases he : (y : ZMod p) = z <;> simp [he]

end EntropySubgroups.Residue

import PNMantissa
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # An eventually small orbit modulo one has a terminating expansion -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def finiteDigits (b : ℕ) (x : ℝ) : Prop :=
  ∃ (k : ℕ) (z : ℤ), (b:ℝ)^k*x = z

theorem gap_int (m : ℤ) (hm : |(m:ℝ)| < 1) : m = 0 := by
  have h : |m| < (1:ℤ) := by exact_mod_cast hm
  rw [abs_lt] at h
  omega

theorem stable {b : ℕ} {δ x : ℝ}
    (hb : 1 < b) (hd : ((b:ℝ)+1)*δ ≤ 1)
    (k : ℕ) (h : ∀ i ≥ k, ∃ z : ℤ, |(b:ℝ)^i*x-z| < δ) :
    finiteDigits b x := by
  choose z hz using fun n : ℕ => h (k+n) (Nat.le_add_right _ _)
  have pos : (1:ℝ) < b := by exact_mod_cast hb
  have succ (n : ℕ) : (z (n+1):ℝ) = b*(z n:ℝ) := by
    have h1 := hz (n+1)
    rw [← add_assoc, pow_succ',mul_assoc] at h1
    have h2 := mul_lt_mul_of_pos_left (hz n) (by linarith : 0 < (b:ℝ))
    have combine : (b:ℝ)*|(b:ℝ)^(k+n)*x-z n| =
        |(b:ℝ)*((b:ℝ)^(k+n)*x-z n)| := by
      rw [abs_mul,abs_of_pos (show 0 < (b:ℝ) by linarith)]
    rw [combine] at h2
    have hi : z (n+1) - b*z n = 0 := by
      apply gap_int
      push_cast
      apply abs_lt.mpr
      rw [mul_sub] at h2
      constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]
    exact_mod_cast sub_eq_zero.mp hi
  have recZ (n : ℕ) : (z n:ℝ) = (b:ℝ)^n*z 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ,ih,pow_succ',mul_assoc]
  refine ⟨k,z 0,?_⟩
  by_contra ne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (δ / |(b:ℝ)^k*x-z 0|) pos
  have h' := hz n
  rw [recZ n, add_comm k n, pow_add, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (pow_pos (by linarith : 0 < (b:ℝ)) n)] at h'
  exact (not_lt_of_ge ((div_lt_iff₀ hpos).mp hn).le) h'

theorem countable_digits {b : ℕ} (hb : 1 < b) :
    {x : ℝ | finiteDigits b x}.Countable := by
  let f : ℕ × ℤ → ℝ := fun kn => (kn.2:ℝ) / (b:ℝ)^kn.1
  apply (Set.countable_range f).mono
  intro x hx
  obtain ⟨k,n,eq⟩ := hx
  refine ⟨(k,n), ?_⟩
  have hb' : 0 < (b:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  exact (div_eq_iff (pow_pos hb' k).ne').mpr (by simpa [mul_comm] using eq.symm)

end Normality

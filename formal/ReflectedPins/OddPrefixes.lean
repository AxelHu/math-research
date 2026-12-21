import ReflectedPins.Horizon

/-! An odd marker prefix is the average of the two adjacent even prefixes. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)


def radius (u : ℕ) := (u+2)/2

theorem radius_pos (u : ℕ) : 1 ≤ radius u := by unfold radius;omega
theorem radius_small (u : ℕ) : radius u ≤ u+1 := by unfold radius;omega
theorem radius_cover (u : ℕ) : u+1 ≤ 2*radius u := by unfold radius;omega
theorem radius_double (u : ℕ) : 2*radius u-1 ≤ u+1 := by unfold radius;omega

def ending (b a : ℕ) := seg (flag R.S) (b+1-a) a

def Lower (b u : ℕ) (δ : ℝ) :=
  ∀ l : ℕ, 0 < l → l ≤ radius u → δ*l ≤ R.ending b l

theorem pairs_ending (ha : a ≤ b) :
    seg (R.markers b) 0 (2*a) = 2*R.ending b a := by
  rw [R.marker_pairs]
  unfold ending seg
  congr 1
  rw [←sum_range_reflect (fun j => flag R.S (b+1-a+j)) a]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show b+1-a+(a-1-j)=b-j by omega]

theorem odd_ending (b k : ℕ) :
    2*seg (R.markers b) 0 (2*k+1) =
      seg (R.markers b) 0 (2*k)+seg (R.markers b) 0 (2*(k+1)) := by
  rw [show 2*(k+1)=2*k+1+1 by omega]
  unfold seg markers
  rw [sum_range_succ _ (2*k+1),sum_range_succ _ (2*k)]
  simp only [zero_add,show (2*k+1)/2=k by omega,show 2*k/2=k by omega]
  ring

theorem even_lower (h : R.Lower b u δ) (hu : u < b) {k : ℕ} (hk : k ≤ radius u) :
    δ*(2*k:ℕ) ≤ seg (R.markers b) 0 (2*k) := by
  rcases Nat.eq_zero_or_pos k with hz|hz
  · simp [hz,seg_zero]
  rw [R.pairs_ending (hk.trans ((radius_small u).trans hu)),Nat.cast_mul,Nat.cast_two]
  linarith only [h k hz hk]

theorem prefix_lower (hi : R.Integral) (hb : b ∈ R.S) (hu : u < b)
    (h : R.Lower b u δ) : (R.horizon hi hb).lowerDensity u δ := by
  intro j hj
  change δ*j ≤ seg (R.markers b) 0 j
  let k := j/2
  have hk : k ≤ radius u := by unfold k radius;omega
  rcases (show j=2*k ∨ j=2*k+1 by unfold k;omega) with he|he
  · rw [he]
    exact R.even_lower h hu hk
  have hs : k+1 ≤ radius u := by unfold radius;omega
  have hw := R.even_lower h hu hk
  have hv := R.even_lower h hu hs
  rw [he]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]
  rw [Nat.cast_mul,Nat.cast_two] at hw
  rw [Nat.cast_mul,Nat.cast_two,Nat.cast_add,Nat.cast_one] at hv
  linarith only [hw,hv,R.odd_ending b k]

end Rows

end ReflectedPins

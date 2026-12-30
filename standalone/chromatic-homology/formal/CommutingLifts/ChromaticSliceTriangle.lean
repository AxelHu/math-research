module
public import CommutingLifts.ChromaticSliceFour

/-!
# Constant propagation and the final triangle relation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {i j k l : V} {x y z : ℕ}

theorem Relations.mid4 (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hx : y < x) (hw : x+y+1 ≤ N) :
    four u i j k l x y = four u i k j l x y := by
  have h1 := hu.reflect4 h.first.mid (x := N-x) (y := y) (by omega) (by omega)
  have h2 := hu.reflect4 h.first.mid.first (x := N-x) (y := y) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega : x ≤ N), hu.four_flip j i, hu.four_flip j k] at h1
  rw [Nat.sub_sub_self (by omega : x ≤ N), hu.four_flip k i] at h2
  exact add_left_cancel (h1.trans h2.symm)

theorem Relations.ref4 (hu : Relations N 1 u) (h : Distinct4 i j k l)
    (hx : y < x) (hw : x+y+1 ≤ N) :
    four u i j k l x y + four u i j k l (N-x) y = 0 := by
  rw [hu.mid4 h (x := N-x) (y := y) (by omega) (by omega)]
  exact hu.reflect4 h hx hw

/-- Three large entries `L,L,y+2`, one small entry `y`. -/
theorem Relations.triangle4 (hu : Relations N 1 u) (h : Distinct4 i j k l)
    {L : ℕ} (hL : L+y+1=N) (hy : y+2 ≤ L) :
    four u i j k l (y+2) y + four u i j k l L y + four u i j k l L y = 0 := by
  let a := dot l y + dot k (y+2) + dot i L + dot j L
  have hi : a i = L := by simp [a, dot_ne h.il, dot_ne h.ik, dot_ne h.ij]
  have hj : a j = L := by simp [a, dot_ne h.jl, dot_ne h.jk, dot_ne h.ij.symm]
  have hk : a k = y+2 := by simp [a, dot_ne h.kl, dot_ne h.ik.symm, dot_ne h.jk.symm]
  have hrest (t) (ht : t ∉ ({i,j,k} : Finset V)) : a t ≤ y := by
    simp at ht
    simp only [a, Pi.add_apply, dot_ne ht.1, dot_ne ht.2.1, dot_ne ht.2.2, add_zero]
    unfold dot
    split <;> omega
  have hmax (t) : a t ≤ L := by
    by_cases ht : t ∈ ({i,j,k} : Finset V)
    · simp at ht
      rcases ht with rfl | rfl | rfl <;> omega
    have := hrest t ht
    omega
  have h0 := hu.triangle a h.ij h.ik h.jk (fun t ↦ by have := hmax t; omega)
    (by simp only [a, Pi.add_apply, sum_add_distrib, dot_total]; omega)
    (by omega) (by omega) (by omega)
    (fun t ht m _ ↦ by have := hrest t ht; have := hmax m; omega)
  have e1 : u i j a = four u i j k l (y+2) y := hu.erase i j _ _ _
  have e2 : u i k a = four u i k j l L y := by
    unfold a four
    rw [add_right_comm _ (dot i L), add_right_comm (dot l y), add_right_comm, hu.erase]
  have e3 : u j k a = four u j k i l L y := by
    unfold a four
    rw [add_right_comm (dot l y), add_right_comm, hu.erase]
  rw [e1, e2, e3, hu.mid4 h.mid (by omega) (by omega),
    hu.mid4 h.first.mid (by omega) (by omega), hu.four_flip j i] at h0
  exact h0

/-- After subtracting any possible middle class, the descending
induction only uses the two stars and the displayed triangle. -/
def NoMiddle (u : V → V → (V → ℕ) → P) (N : ℕ) : Prop :=
  ∀ (i j k l : V) (y : ℕ), Distinct4 i j k l → 0 < y →
    N = 2*y+2 → four u i j k l (y+1) y = 0

theorem Relations.zero4 (hu : Relations N 1 u) (hm : NoMiddle u N)
    (h : Distinct4 i j k l) (hx : y < x) (hy : 0 < y) (hw : x+y+1 ≤ N) :
    four u i j k l x y = 0 := by
  suffices h0 : ∀ d y x, y+d=N → y<x → 0<y → x+y+1≤N →
      ∀ i j k l, Distinct4 i j k l → four u i j k l x y = 0 from
    h0 (N-y) y x (by omega) hx hy hw i j k l h
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t w ht htw hpos hmax i j k l h
    by_cases he : N = 2*t+2
    · have : w=t+1 := by omega
      rw [this]; exact hm _ _ _ _ _ h hpos he
    let L := N-t-1
    have hl : L+t+1=N := by unfold L; omega
    have h0 : t+2 ≤ L := by omega
    have step (a : ℕ) (ha : t<a) (hb : a<L) :
        four u i j k l a t = four u i j k l (a+1) t := by
      let z := N-1-a
      have hz : z+a+1=N := by unfold z; omega
      have hd : four u i l j k z a = 0 := by
        rcases lt_trichotomy z a with hza | hza | hza
        · unfold four
          rw [add_comm]
          exact ih (N-z) (by omega) z a (by omega) hza (by omega) (by omega)
            i l k j h.mid.last.mid
        · rw [hza]; exact hu.tie h.last.mid (by omega)
        · exact ih (N-a) (by omega) a z (by omega) hza (by omega) (by omega)
            i l j k h.last.mid
      have h1 := hu.step4 h hpos ha (by omega : t ≤ z) (by omega)
      rw [hd, add_zero] at h1
      have h2 := hu.reflect4 h (x := a+1) (y := t) (by omega) (by omega)
      rw [show N-(a+1)=z by omega] at h2
      exact add_right_cancel (h1.trans h2.symm)
    have eq (a : ℕ) (ha : t<a) (hb : a≤L) :
        four u i j k l a t = four u i j k l (t+1) t := by
      replace ha : t+1 ≤ a := ha
      induction a, ha using Nat.le_induction with
      | base => rfl
      | succ a hat hi =>
        exact (step a hat hb).symm.trans (hi (by omega))
    have h2 := hu.ref4 h (x := L) (y := t) (by omega) (by omega)
    have h3 := hu.triangle4 h hl h0
    rw [show N-L=t+1 by omega, eq L (by omega) le_rfl] at h2
    rw [eq (t+2) (by omega) h0, eq L (by omega) le_rfl, h2, zero_add] at h3
    exact (eq w htw (by omega)).trans h3

end ChromaticSlice

end
end CommutingLifts

module
public import CommutingLifts.CommonGraphsBag

/-!
# Triangular recovery of functions of the width from binomial observations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Bag
variable {P Q : Bag V R} {w u : Stat V} {n k : ℕ}

/-- A finite moment with an optional auxiliary factor. -/
def moment (w u : Stat V) (j : ℕ) : Stat V := fun H => (w H).choose j * u H

def level (w u : Stat V) (j : ℕ) : Stat V := fun H => if w H = j then u H else 0

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem assemble (w u : Stat V) (F : ℕ → ℕ) (n : ℕ) (H : Net V) (hn : w H ≤ n) :
    ∑ j ∈ range (n+1), F j * level w u j H = F (w H) * u H := by
  simp only [level,mul_ite,mul_zero,sum_ite_eq,mem_range,Nat.lt_succ_iff,hn,ite_true]

theorem supported (P : Bag V R) (w u : Stat V) (hn : ∀ i, w (P.graph i) ≤ n)
    (F : ℕ → ℕ) : P.mass (fun H => F (w H)*u H) =
    ∑ j ∈ range (n+1), (F j:R)*P.mass (level w u j) := by
  have he := P.mass_total (range (n+1)) (fun j H => F j * level w u j H)
  simpa only [mass_scale] using
    (congr_mass (P:=P) (fun i => assemble w u F n (P.graph i) (hn _))).symm.trans he

theorem lower_level {j : ℕ} (hp : ∀ i, w (P.graph i) ≤ n) (hq : ∀ i, w (Q.graph i) ≤ n)
    (hh : P.Same Q (moment w u j))
    (hbig : ∀ i, j < i → P.Same Q (level w u i)) : P.Same Q (level w u j) := by
  by_cases hj : n < j
  · have he (B : Bag V R) (h : ∀ i, w (B.graph i) ≤ n) :
        B.mass (level w u j) = 0 := by
      rw [mass]
      apply sum_eq_zero
      intro i _
      simp [level,show w (B.graph i) ≠ j by have := h i;omega]
    rw [Same,he _ hp,he _ hq]
  let F := fun x : ℕ => x.choose j
  change P.mass (fun H => F (w H)*u H) = Q.mass (fun H => F (w H)*u H) at hh
  have hm : j ∈ range (n+1) := mem_range.mpr (by omega)
  rw [P.supported w u hp F,Q.supported w u hq F,
    ← add_sum_erase _ _ hm,← add_sum_erase _ (fun i => (F i:R)*Q.mass (level w u i)) hm,
    show F j=1 from Nat.choose_self j,Nat.cast_one,one_mul,one_mul] at hh
  have ht : ∑ i ∈ (range (n+1)).erase j, (F i:R)*P.mass (level w u i) =
      ∑ i ∈ (range (n+1)).erase j, (F i:R)*Q.mass (level w u i) := by
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
    · simp [F,Nat.choose_eq_zero_of_lt h]
    rw [hbig i h]
  rw [ht] at hh
  exact add_right_cancel hh

theorem recover {j : ℕ} (hp : ∀ i, w (P.graph i) ≤ n)
    (hq : ∀ i, w (Q.graph i) ≤ n)
    (h : ∀ i, k ≤ i → P.Same Q (moment w u i)) (hj : k ≤ j) :
    P.Same Q (level w u j) := by
  suffices ∀ d j, k ≤ j → n < j+d → P.Same Q (level w u j) from
    this (n+1) j hj (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj hd
    apply lower_level hp hq (h j hj)
    intro i hi
    have hn (B : Bag V R) (hb : ∀ x, w (B.graph x) ≤ n) :
        B.mass (level w u i) = 0 := by
      apply sum_eq_zero
      intro x _
      simp [level,show w (B.graph x) ≠ i by have := hb x; omega]
    rw [Same,hn _ hp,hn _ hq]
  | succ d ih =>
    intro j hj hd
    exact lower_level hp hq (h j hj) (fun i hi => ih i (by omega) (by omega))

theorem use_moments (hp : ∀ i, w (P.graph i) ≤ n) (hq : ∀ i, w (Q.graph i) ≤ n)
    (h : ∀ i, k ≤ i → P.Same Q (moment w u i))
    (F : ℕ → ℕ) (hf : ∀ i, i < k → F i = 0) :
    P.Same Q (fun H => F (w H)*u H) := by
  rw [Same,P.supported w u hp F,Q.supported w u hq F]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_or_ge i k with e|e
  · simp [hf i e]
  rw [recover hp hq h e]

end Bag

end Net

end CommonGraphs

end
end CommutingLifts

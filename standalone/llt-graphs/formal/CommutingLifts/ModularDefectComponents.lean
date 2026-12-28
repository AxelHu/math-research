module
public import CommutingLifts.ModularDefectTest

/-!
# The components of an ordered unit interval graph and their possible clique prefixes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


structure Component (n : ℕ) (d : ℕ → ℕ) (l r : ℕ) : Prop where
  ordered : l ≤ r
  bound : r < n
  start : d l = 0
  inside : ∀ i, l < i → i ≤ r → 0 < d i
  stop : r+1 < n → d (r+1) = 0

/-- In the component l,...,r the vertices before p form a clique, p sees a
terminal segment of that clique and all later vertices have just one neighbour
to the left. The choice p = l includes paths and singletons. -/
def Melting (d : ℕ → ℕ) (l r : ℕ) :=
  ∃ p, l ≤ p ∧ p ≤ r ∧
    (∀ i, l ≤ i → i < p → d i = i-l) ∧
    d p ≤ p-l ∧ (∀ i, p < i → i ≤ r → d i = 1)

def MeltingUnion (n : ℕ) (d : ℕ → ℕ) :=
  ∀ l r, Component n d l r → Melting d l r

variable {d : ℕ → ℕ} {l r j : ℕ} (hd : Shape n d)

include hd in
theorem covering (hj : j < n) :
    ∃ l r, Component n d l r ∧ l ≤ j ∧ j ≤ r := by
  let A := (range (j+1)).filter fun i => d i = 0
  have hz := hd.bound 0 (by omega)
  have has : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
  let l := A.max' has
  obtain ⟨hl,zero⟩ := mem_filter.mp (max'_mem A has)
  have hlj : l ≤ j := Nat.le_of_lt_succ (mem_range.mp hl)
  have inside : ∀ i, l < i → i ≤ j → 0 < d i := by
    intro i e f
    by_contra! k
    exact e.not_ge (le_max' A i (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩))
  let B := (range n).filter fun k => ∀ i, l < i → i ≤ k → 0 < d i
  have jB : j ∈ B := mem_filter.mpr ⟨mem_range.mpr hj,inside⟩
  have hasB : B.Nonempty := ⟨j,jB⟩
  let r := B.max' hasB
  have hr : r ∈ B := max'_mem B hasB
  have hrn := mem_range.mp (mem_filter.mp hr).1
  have hjr : j ≤ r := le_max' B _ jB
  have intr := (mem_filter.mp hr).2
  refine ⟨l,r,⟨by omega,hrn,zero,intr,?_⟩,hlj,hjr⟩
  intro h
  by_contra! k
  have hr' : r+1 ∈ B := by
    refine mem_filter.mpr ⟨mem_range.mpr h,?_⟩
    intro i e f
    by_cases hm : i ≤ r
    · exact intr i e hm
    rw [show i = r+1 by omega]
    exact Nat.pos_of_ne_zero k
  exact (Nat.not_succ_le_self r) (le_max' B _ hr')

variable (hc : Component n d l r)

include hd hc in
theorem component_bound {i : ℕ} (hi : l ≤ i) (hr : i ≤ r) : d i ≤ i-l := by
  have := hc.bound
  have := hc.start
  rcases lt_or_eq_of_le hi with h|rfl
  · have := hd.slope _ _ h (by omega)
    omega
  omega

include hd hc in
theorem previous_full (ok : passes n d) (hj : l ≤ j) (hr : j ≤ r) (h : 2 ≤ d j) :
    d (j-1) = (j-1)-l := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have := component_bound hd hc hj hr
    have := hc.bound
    have hrec : d (j-1) = d (j-2) + 1 := by
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
      simpa using ok k (by omega) h
    by_cases first : j-2 = l
    · rw [first,hc.start] at hrec
      omega
    have := hc.inside (j-2) (by omega) (by omega)
    have g := ih (j-1) (by omega) (by omega) (by omega) (by omega)
    rw [show j-1-1 = j-2 by omega] at g
    omega

end Board

end ModularDefect

end
end CommutingLifts

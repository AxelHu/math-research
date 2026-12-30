module

public import PriceSpectrum.Index

/-! The common slot weights miss at least one vertex of the path. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {n : ℕ}

/-- The positive weights, reserving a different symbol for the empty slot. -/
def PosEq (p a x y : ℕ) := 0 < x ∧ 0 < y ∧ x ≡ y [MOD p^a-1]

theorem missing (hp : 1 < p) (M : Marks a) (hm : size M = d)
    (r : Fin a → Fin n → Fin a)
    (ht : ∀ i, value p (∑ t, mark (r i t) 1) i = value p M i)
    (k : Fin (d+1) → ℕ) :
    ∃ i : Fin a, ∀ u : Fin n → Fin (d+1), ¬ ∀ j,
      PosEq p a (∑ t, if u t = j then p^(r i t).val else 0) (k j) := by
  by_contra! h
  choose u hu using h
  let X := fun i j => assigned (r i) (u i) j
  have hx (i j) : PosEq p a (value p (X i j) 0) (k j) := by
    unfold X
    rw [assigned_value]
    exact hu i j
  have hx' (i j) : 0 < size (X i j) := value_pos (hx i j).1
  choose N hn hsame hd using fun j => normal hp _ (hx' 0 j)
  have hb (i j) : value p (N j) i ≤ value p (X i j) i := by
    apply normal_le hp (hx' i j) _ (hd j)
    refine (hsame j).trans ?_
    exact (hx 0 j).2.2.trans (hx i j).2.2.symm
  have hsm : size (∑ j, N j) ≤ size M := by
    apply mass_compare hp
    intro i
    rw [← ht i,← assigned_total _ (u i),value_sum,value_sum]
    exact sum_le_sum fun j _ => hb i j
  rw [size_sum, hm] at hsm
  have hge : ∑ _j : Fin (d+1), 1 ≤ ∑ j, size (N j) :=
    sum_le_sum fun j _ => hn j
  simp at hge
  omega

end PhasePrices.Spectrum

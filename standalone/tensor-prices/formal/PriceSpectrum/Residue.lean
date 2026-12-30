module

public import PriceSpectrum.Moves

/-! Residues of the length of each possible refinement. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
variable {X Y B : Paint C a} {c d' : C} {i : Fin a}


theorem turn_residue (hp : 1 < p) (a : ℕ) : p-1 ∣ p^a-1 := by
  have h : 1 ≡ p [MOD p-1] := (Nat.modEq_iff_dvd' hp.le).mpr (dvd_refl _)
  refine (Nat.modEq_iff_dvd' (Nat.one_le_pow a p hp.pos)).mp ?_
  simpa using h.pow a

theorem Above.residue (hp : 1 < p) {M N : Marks a} (h : Above p M N) :
    size N ≡ size M [MOD p-1] := by
  by_cases he : M = N
  · rw [he]
  obtain ⟨i,T,ht,hh⟩ := h.reduce hp he
  refine (Above.residue hp hh).trans ?_
  rw [ht,size_add,size_add,size_mark,size_mark]
  exact Nat.ModEq.add_left _ ((Nat.modEq_iff_dvd' hp.le).mpr (dvd_refl _))
termination_by size M
decreasing_by
  rw [ht,size_add,size_add,size_mark,size_mark]
  omega

omit [DecidableEq C] in
theorem Covers.residue (hp : 1 < p) (h : Covers p X B) :
    len B ≡ len X [MOD p-1] := by
  rw [len_eq,len_eq]
  classical
  induction (univ : Finset C) using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact ((h i).residue hp).add ih

end PhasePrices.Spectrum

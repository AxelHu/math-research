module

public import PriceHull.Minimal

/-!
# Joint extension constraints

A single admissible list can be used in every upper-bound problem.
For a finite family of tensor tests, the assisted value of their
grouped product detects whether the individual minima coincide at
some placement.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set

variable {E I J U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Nonempty I] [Countable J] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {x : I → E} {H : Prices U (I ⊕ J) E} {extensions : Set (U → ℝ)}
  (D : FlatSystem H x extensions)

include D in
theorem simultaneous_bounds {ι : Type*} (A : ι → U) (cost : ι → ℝ) :
    (∃ p ∈ extensions, ∀ i, p (A i) ≤ cost i) ↔
    ∃ z, Admissible x z ∧ ∀ i, H (A i) (pair x z) ≤ cost i := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨z,hz,hle⟩ := dominated_by_placement D hp
    exact ⟨z,hz,fun i => (hle _).trans (h i)⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨_,D.placed z hz,h⟩

include D in
theorem common_minimum_iff {ι : Type*} [Fintype ι] {β : U → ℝ}
    (he : ExactExtension extensions β) (A : ι → U) (B : U)
    (hprod : ∀ p ∈ extensions, p B = ∑ i, p (A i)) :
    (∃ z, Admissible x z ∧ ∀ i, H (A i) (pair x z) = β (A i)) ↔
      β B = ∑ i, β (A i) := by
  have lower {z : J → E} (hz : Admissible x z) (V : U) :
      β V ≤ evaluation H x z V := (he V).2 ⟨_,D.placed z hz,rfl⟩
  obtain ⟨z,hz,hbest⟩ := (assisted_minimum D he B).1
  have hsum : ∑ i, evaluation H x z (A i) = β B :=
    (hprod _ (D.placed z hz)).symm.trans hbest
  have hle : ∀ i ∈ Finset.univ, β (A i) ≤ evaluation H x z (A i) :=
    fun _ _ => lower hz _
  constructor
  · rintro ⟨v,hv,h⟩
    have hu := lower hv B
    rw [hprod _ (D.placed v hv)] at hu
    refine le_antisymm (hu.trans_eq (Finset.sum_congr rfl (fun i _ => h i))) ?_
    exact (Finset.sum_le_sum hle).trans_eq hsum
  · intro h
    have hi := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum.trans h).symm
    exact ⟨z,hz,fun i => (hi i (Finset.mem_univ i)).symm⟩

end PhasePrices.Hull

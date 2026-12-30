module

public import PriceRecordArity.Pair

/-! At two records the two identifications remain independent. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

theorem raw_two (n : Normalized L) : Raw (Fin 2) L f g ↔ RecordEq L f g := by
  constructor
  · intro h
    obtain ⟨P,b,hP⟩ := h.affine n
    exact ⟨P 0,P 1,b,hP.pair (by decide : (0 : Fin 2) ≠ 1)⟩
  · rintro ⟨P,Q,b,a,c,t,ht⟩
    apply Corrects.raw (P := ![P,Q]) (b := b)
    refine ⟨![a,c],fun j v => t j (v 0) (v 1),fun x => ?_⟩
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ht (x 0) (x 1)

theorem raw_two_iff_bilateral [Nonempty J] (n : Normalized L) :
    Raw (Fin 2) L f g ↔ ∃ (Q : X ≃ₗ[K] Y) (b : I → Y) (A : Module.End K X),
      Bilateral L f (affine g Q.toLinearMap b) A :=
  (raw_two n).trans record_iff_bilateral

end PhasePrices.RecordArity

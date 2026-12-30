module
public import CommutingLifts.BicumulantsHomogeneous

/-!
# Degree by degree the column counts are the intrinsic apolar ranks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

/-- A rank in the monomial pairing. No choice of representatives enters
the definition. The row monomials may be arbitrary. -/
def sizes (d : Bi) : Set ℕ := {n | ∃ (u v : Fin n → Word B G),
  (∀ i, (v i).wt = d) ∧ (D.gram c u v).det ≠ 0}

def mult (d : Bi) := sSup (D.sizes c d)

variable [Fintype I] (u v : I → Word B G) (d : Bi)

theorem attained (hf : (D.gram c u v).det ≠ 0) :
    Fintype.card {i : I // (v i).wt = d} ∈ D.sizes c d := by
  let J := {i : I // (v i).wt = d}
  let e := (Fintype.equivFin J).symm
  let f := Subtype.val ∘ e
  obtain ⟨r,t,h⟩ := D.restrict_minor c u v hf f (Subtype.val_injective.comp e.injective)
  exact ⟨u ∘ r,v ∘ f ∘ t,fun j => (e (t j)).property,same_det h⟩

theorem upper [CharZero K] (hf : (D.gram c u v).det ≠ 0) (hr : Fintype.card I = (op c).rank)
    (n : ℕ) (hn : n ∈ D.sizes c d) : n ≤ Fintype.card {i : I // (v i).wt = d} := by
  obtain ⟨x,y,hy,hxy⟩ := hn
  let f : {i : I // ¬(v i).wt = d} → I := Subtype.val
  obtain ⟨r,t,h⟩ := D.restrict_minor c u v hf f Subtype.val_injective
  have hne (i) (j) : ((v ∘ f ∘ t) i).wt ≠ (y j).wt := by
    rw [hy]
    exact (t i).property
  have hh := D.juxtapose c _ _ h x y (same_det hxy) hne
  have hb := D.full_bound c _ _ (same_det hh)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_subtype_compl] at hb
  omega

theorem mult_eq [CharZero K] (hf : (D.gram c u v).det ≠ 0)
    (hr : Fintype.card I = (op c).rank) :
    D.mult c d = Fintype.card {i : I // (v i).wt = d} :=
  IsGreatest.csSup_eq ⟨D.attained c u v d hf,fun n hn => D.upper c u v d hf hr n hn⟩

end Packed

end Bicumulants

end
end CommutingLifts

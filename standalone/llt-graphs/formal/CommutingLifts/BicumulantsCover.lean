module
public import CommutingLifts.CumulantsCharacteristic

/-!
# Relative cochains after identifying the two distinguished colors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Chains Coordinate Restrictions Matrix

/-- Matrices in a common generic fiber. In applications these are the
evaluations on the discrete color partition, after substitution. -/
structure Cover (K : Type*) [Field K] (s : ℕ) (I : Type*) [Fintype I] where
  eval : Part s → Matrix I I (Pol K s)
  inj : ∀ a, Function.Injective (eval a).mulVec
  refine : ∀ a b : Part s, a ≤ b → ∀ x, ∃ y, eval a *ᵥ y = eval b *ᵥ x

namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)

def diagram : Diagram (Part s) (Pol K s) (I → Pol K s) where
  B _ := I
  emb b := (F.eval b).mulVecLin
  inj := F.inj
  res a b h v hv := by
    obtain ⟨u,rfl⟩ := hv
    exact F.refine a b h u

/-- At a prime off the origin, some proper cut is invisible to the
diagram. Only a common multiple of the inverse denominators is needed. -/
def Away : Prop :=
  ∀ P : Ideal (Pol K s), P.IsPrime → ∀ i : Fin s, MvPolynomial.X i ∉ P →
    ∃ η : Part s, η ≠ ⊤ ∧ ∃ a : Pol K s, a ∉ P ∧
      F.diagram.Clears (fun b => b ⊓ η) a

theorem nilpotent (h : F.Away) (i : Fin s) :
    ∃ n : ℕ, F.diagram.complex.Killed (MvPolynomial.X i ^ n) := by
  change MvPolynomial.X i ∈ F.diagram.complex.ann.radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  obtain ⟨hle,hp⟩ := hP
  by_contra hi
  obtain ⟨η,hη,a,ha,hc⟩ := h P hp i hi
  apply ha
  apply hle
  apply F.diagram.contracted (m := fun b => b ⊓ η)
    (fun _ _ hab => inf_le_inf_right η hab) (fun _ => inf_le_left) _ hc
  intro b he
  exact hη (top_le_iff.mp (he ▸ (show b ⊓ η ≤ η from inf_le_right)))

theorem exact (h : F.Away) (i : ℕ) (hi : i < s) (v : F.diagram.Vec (i+1))
    (hv : F.diagram.boundary (i+1) v = 0) :
    ∃ u, v = F.diagram.boundary i u := by
  refine (Coordinate.flag F.diagram.complex).exact_below ?_ i hi v hv
  intro k hk
  simpa only [flag,coords,dite_eq_left hk] using F.nilpotent h ⟨k,hk⟩

theorem above_top (i : ℕ) (hi : s < i) (v : F.diagram.Vec (i+1)) : v = 0 := by
  apply F.diagram.ext
  intro l hl
  have := chains_end hl
  omega

end Cover

end Bicumulants

end
end CommutingLifts

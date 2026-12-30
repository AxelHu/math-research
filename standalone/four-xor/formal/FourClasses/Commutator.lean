module

public import FourClasses.Minimum

@[expose] public section

/-! # Comparison with the commutator formula in the nondegenerate case -/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {J : Pairing G}

theorem defect_image (hj : Symplectic J) (ha : Admissible D J) (T : G →+ G) :
    size (defect D (J.comp T)) =
      Nat.card (Set.range (T.comp D.M.toAddMonoidHom - D.M.toAddMonoidHom.comp T)) := by
  let L := T.comp D.M.toAddMonoidHom - D.M.toAddMonoidHom.comp T
  have he : defect D (J.comp T) = J.comp L := by
    ext x y
    change J (T (D.M x)) y - J (T x) (D.M y) = J (T (D.M x) - D.M (T x)) y
    rw [map_sub, AddMonoidHom.sub_apply, ha.balanced]
  rw [he]
  let f : L.range → (J.comp L).range := fun x =>
    ⟨J x.val,by
      obtain ⟨z,hz⟩ := x.property
      exact ⟨z,congrArg J hz⟩⟩
  have hi : Function.Injective f := fun x y h => Subtype.ext (hj.perfect.1 (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := y.property
    exact ⟨L.rangeRestrict z,Subtype.ext hz⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem endomorphism_iff (hj : Symplectic J) (T : G →+ G) :
    (∀ x y, alt (J.comp T) x y = J x y) ↔ ∀ x y, J (T x) y + J x (T y) = J x y := by
  have he (x y) : alt (J.comp T) x y = J (T x) y + J x (T y) := by
    change J (T x) y - J (T y) x = _
    rw [hj.skew (T y),sub_neg_eq_add]
  simp only [he]

theorem rho_commutator [Finite G] (hj : Symplectic J) (ha : Admissible D J) :
    IsLeast {v : ℕ | ∃ T : G →+ G, (∀ x y, J (T x) y + J x (T y) = J x y) ∧
      Nat.card (Set.range (T.comp D.M.toAddMonoidHom - D.M.toAddMonoidHom.comp T)) = v}
      (rho D J) := by
  constructor
  · obtain ⟨P,hp,he⟩ := rho_spec ha
    let T := hj.duality.symm.toAddMonoidHom.comp P
    have hT : J.comp T = P := AddMonoidHom.ext fun x => hj.duality.apply_symm_apply (P x)
    refine ⟨T,(endomorphism_iff hj T).mp ?_,?_⟩
    · rwa [hT]
    · rwa [← defect_image hj ha,hT]
  · rintro v ⟨T,hT,rfl⟩
    rw [← defect_image hj ha]
    exact rho_le D ((endomorphism_iff hj T).mpr hT)

end FourClasses
end

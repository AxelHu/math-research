import CutOverlaps.EliminationCount

/-! In the span of the two spaces of multiples there
is a nonzero polynomial independent of the last coordinate. -/

noncomputable section
open MvPolynomial Module
namespace CutOverlaps.Elimination

variable {p q : Poly} {d e n : ℕ}

theorem rank_bound (hp : p ≠ 0) (hq : q ≠ 0)
    (left : ∀ i, degreeOf i p ≤ d) (right : ∀ i, degreeOf i q ≤ e)
    (room : d+e ≤ n) (wide : 6*d*e ≤ n) :
    finrank ℂ (box n n n) + finrank ℂ (multiples (p*q) n) <
      finrank ℂ (box n n 0) + finrank ℂ (multiples p n) + finrank ℂ (multiples q n) := by
  rw [volume,volume,multiplicity (mul_ne_zero hp hq),multiplicity hp,multiplicity hq]
  simp only [degreeOf_mul_eq hp hq]
  exact count room wide (left 0) (left 1) (left 2) (right 0) (right 1) (right 2)

theorem kernel (hp : p ≠ 0) (hq : q ≠ 0) (prime : IsRelPrime p q)
    (left : ∀ i, degreeOf i p ≤ d) (right : ∀ i, degreeOf i q ≤ e)
    (room : d+e ≤ n) (wide : 6*d*e ≤ n) :
    ∃ u : Poly, u ≠ 0 ∧ u ∈ box n n 0 ∧ ∃ a b : Poly, u = p*a + q*b := by
  have first (i) := (left i).trans ((Nat.le_add_right _ _).trans room)
  have second (i) := (right i).trans ((Nat.le_add_left _ _).trans room)
  have lower := rank_bound hp hq left right room wide
  have loss := Submodule.finrank_mono (overlap prime first)
  let X := multiples p n ⊔ multiples q n
  let Y := box n n 0
  have all : X ⊔ Y ≤ box n n n := by
    refine sup_le (sup_le (filled first) (filled second)) ?_
    intro v hv
    obtain ⟨x,y,z⟩ := inside.mp hv
    exact inside.mpr ⟨x,y,z.trans (Nat.zero_le _)⟩
  have total := Submodule.finrank_mono all
  have sum : finrank ℂ X + finrank ℂ ↥(multiples p n ⊓ multiples q n) =
      finrank ℂ (multiples p n) + finrank ℂ (multiples q n) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have pieces := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have pos : 0 < finrank ℂ ↥(X ⊓ Y) := by
    change _ < finrank ℂ Y + _ + _ at lower
    omega
  obtain ⟨u,ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  obtain ⟨a,ha,b,hb,same⟩ := Submodule.mem_sup.mp u.property.1
  obtain ⟨A,rfl⟩ := divides ha
  obtain ⟨B,rfl⟩ := divides hb
  exact ⟨u,fun h => ne (Subtype.ext h),u.property.2,A,B,same.symm⟩

end CutOverlaps.Elimination

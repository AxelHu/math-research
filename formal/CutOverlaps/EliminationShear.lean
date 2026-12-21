import CutOverlaps.EliminationCompose

/-! The involution (X,Y,Z) ↦ (X,Z−Y,Z) converts a pair
of graph equations into a difference equation. -/

noncomputable section
open MvPolynomial
namespace CutOverlaps.Elimination

variable {p q : Poly} {d : ℕ}

def shear : Poly →ₐ[ℂ] Poly := aeval ![X 0,X 2-X 1,X 2]

theorem shear_shear (p : Poly) : shear (shear p) = p := by
  have h : shear.comp shear = AlgHom.id ℂ Poly := by
    ext i
    fin_cases i <;> simp [shear]
  exact DFunLike.congr_fun h p

theorem shear_ne (hp : p ≠ 0) : shear p ≠ 0 := by
  intro zero
  apply hp
  rw [←shear_shear p,zero,map_zero]

theorem fixed (low : degreeOf 1 p ≤ 0) : shear p = p := by
  refine hom_congr_vars (f₁ := shear.toRingHom) (f₂ := RingHom.id Poly) ?_ ?_ rfl
  · ext z
    simp [shear]
  intro i hi _
  have dist : i ≠ 1 := by rintro rfl; exact variable_free low hi
  fin_cases i <;> simp [shear] at dist ⊢

theorem shear_eval (x y z : ℂ) (small : p ∈ box d d 0) :
    eval ![x,y,z] (shear p) = eval ![x,z-y,0] p := by
  have h : (eval ![x,y,z]).comp shear.toRingHom = eval ![x,z-y,z] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shear]
    intro i
    fin_cases i <;> simp [shear]
  exact (DFunLike.congr_fun h p).trans (last small)

theorem shear_shared (hp : p ≠ 0) (hq : q ≠ 0)
    (left : degreeOf 1 p ≤ 0) (right : degreeOf 2 q ≤ 0) : Shared p (shear q) 0 := by
  intro h dh eh i hi
  have low := (below hp dh 1).trans left
  have factor := map_dvd shear eh
  rw [fixed low,shear_shear] at factor
  fin_cases i
  · exact False.elim (hi rfl)
  · exact low
  exact (below hq factor 2).trans right

end CutOverlaps.Elimination

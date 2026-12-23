import CutOverlaps.PlaceSelectLines

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {X Y H M : Mat} {D : Finset Mat}

theorem scalar_obstruction (sy : Y.det ≠ 0)
    (ne : X*H*(Y*H) ≠ Y*H*(X*H)) : ∀ c : ℂ, X * Y⁻¹ ≠ c • (1:Mat) := by
  intro c eq
  have x : X = c • Y := by
    simpa only [mul_assoc,adj sy,mul_one,smul_mul_assoc,one_mul] using
      congrArg (fun T => T*Y) eq
  apply ne
  rw [x,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]

theorem lift_eig (sy : Y.det ≠ 0) (sh : H.det ≠ 0) {z : Vec} (nz : z ≠ 0)
    {a b : ℂ} (x : (X*H).mulVec z = a • z) (y : (Y*H).mulVec z = b • z) :
    (X*Y⁻¹).mulVec z = (a/b) • z := by
  have nb : b ≠ 0 := by
    intro hb
    rw [hb,zero_smul] at y
    exact nonsing sy sh (kill_iff.mpr ⟨z,nz,y⟩)
  apply smul_right_injective _ nb
  dsimp only
  rw [← mulVec_smul, ← y, mulVec_mulVec, mul_assoc, adj_assoc sy,x,smul_smul,
    mul_div_cancel₀ _ nb]

theorem Frame.connector (d : Frame D) (ok : ∀ Z ∈ D, Signed Z)
    (sx : X.det ≠ 0) (sy : Y.det ≠ 0) (ne : X*H*(Y*H) ≠ Y*H*(X*H)) :
    ∃ h ∈ D, Independent (X*h) (Y*h) := by
  have ns := scalar_obstruction sy ne
  obtain ⟨a,b,e,k⟩ := roots (X*Y⁻¹)
  obtain ⟨f,nf,tr⟩ := tested_line ns sx a
  obtain ⟨g,ng,ts⟩ := tested_line ns sx b
  obtain ⟨h,hh,r⟩ := d (fun i => if i = 0 then f else g)
    (fun i => by dsimp only; split <;> assumption)
  refine ⟨h,hh,?_⟩
  intro z nz u w x y
  have eq := lift_eig sy (ok h hh).ne nz x y
  rcases root_cases e k nz eq with t|t
  · rw [t] at eq
    exact tr h (r 0) z nz eq u x
  rw [t] at eq
  exact ts h (r 1) z nz eq u x

end CutOverlaps.PlaceSelect

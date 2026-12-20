import DependentRotations.WeakDetSmooth

/-!
# The derivative along one scalar block
-/

noncomputable section
namespace DependentRotations.Mixing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (F : V →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ) {X : V} {z : ℂ}

theorem det_scalar_path (hX : F X = z • 1) :
    HasDerivAt (fun t : ℝ => Matrix.det (1 + F (t • X))) ((m:ℂ)*z) 0 := by
  have he (t : ℝ) : (1 + F (t • X)).det = (1 + (t:ℂ)*z)^m := by
    have hm : 1 + F (t • X) = (1 + (t:ℂ)*z) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [map_smul,hX,← smul_assoc,Complex.real_smul,add_smul,one_smul]
    rw [hm,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  simp only [he]
  have hd := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const z).const_add (1 : ℂ)
  simpa using hd.pow m

theorem det_slope [FiniteDimensional ℝ V] (hX : F X = z • 1) :
    fderiv ℝ (fun Y => Matrix.det (1 + F Y)) 0 X = (m:ℂ)*z := by
  have ht : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const X
  have hd := (differentiable_shift_det F 0).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) ht (zero_smul ℝ X).symm
  exact hd.unique (det_scalar_path F hX)

end DependentRotations.Mixing

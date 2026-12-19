import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! Given one member of an analytic family, build a scalar analytic
minor witnessing its full rank. The square matrix is normalized to
the identity at that member, even for a rank-zero reference. -/
noncomputable section
namespace ResonantClocks.GenericRank
open Module

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem analytic_det {J : Type*} [Fintype J] [DecidableEq J] {Ω : Set X}
    {M : X → Matrix J J ℝ} (h : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) Ω) :
    AnalyticOnNhd ℝ (fun x => (M x).det) Ω := by
  intro x hx
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_prod
  exact fun i _ => h _ _ x hx

theorem rank_of_minor {n : ℕ} (L : Y →ₗ[ℝ] Z) (R : Z →ₗ[ℝ] (Fin n → ℝ)) (v : Fin n → Y)
    (hd : (Matrix.of fun i j => R (L (v j)) i).det ≠ 0) :
    n ≤ finrank ℝ (LinearMap.range L) := by
  let w : Fin n → LinearMap.range L := fun j => L.rangeRestrict (v j)
  have hi : LinearIndependent ℝ w :=
    LinearIndependent.of_comp (R.comp (LinearMap.range L).subtype)
      (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  simpa using hi.fintype_card_le_finrank

theorem analytic_minor {Ω : Set X} (L : X → Y →ₗ[ℝ] Z)
    (h : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω) (a : X) :
    ∃ g : X → ℝ, AnalyticOnNhd ℝ g Ω ∧ g a = 1 ∧
      ∀ x, g x ≠ 0 → finrank ℝ (LinearMap.range (L a)) ≤ finrank ℝ (LinearMap.range (L x)) := by
  let U := LinearMap.range (L a)
  let n := finrank ℝ U
  let b := Module.finBasis ℝ U
  choose v hv using fun j : Fin n => (L a).surjective_rangeRestrict (b j)
  obtain ⟨π,hπ⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let R : Z →ₗ[ℝ] (Fin n → ℝ) := b.equivFun.toLinearMap.comp π
  let M (x : X) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => R (L x (v j)) i
  refine ⟨fun x => (M x).det,analytic_det ?_,?_,fun x => rank_of_minor (L x) R v⟩
  · intro i j x hx
    let r := ((LinearMap.proj i).comp R).toContinuousLinearMap
    exact (r.analyticAt _).comp (h (v j) x hx)
  · have he : M a = 1 := by
      ext i j
      have eq : π (L a (v j)) = b j := by
        have hu := LinearMap.congr_fun hπ ((L a).rangeRestrict (v j))
        exact hu.trans (hv j)
      change b.equivFun (π (L a (v j))) i = _
      rw [eq,b.equivFun_apply,b.repr_self,Matrix.one_apply,Finsupp.single_apply]
      simp [eq_comm]
    change (M a).det = 1
    rw [he,Matrix.det_one]

end ResonantClocks.GenericRank

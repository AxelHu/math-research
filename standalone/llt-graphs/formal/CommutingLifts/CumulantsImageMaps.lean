module
public import CommutingLifts.CumulantsImage

/-!
# Diagram-level normalized inclusions and their full polynomial quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open MvPolynomial Matrix ColorTable Restrictions
open scoped Classical
variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L] [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ}

namespace Setting
variable (D : g.Setting s) (A : Stock V L) (π : Part s)

variable (σ : Part s)

/-- The restriction between full image spaces, defined over diagram
variables. There is still no identification of variables by color. -/
def divided (h : σ ≤ π) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] :
    D.image A π K →ₗ[MvPolynomial T K] D.image A σ K :=
  (D.chart A σ K).toLinearMap.comp
    (((D.R A K).display.step π σ h).mulVecLin.comp (D.chart A π K).symm.toLinearMap)

theorem divided_spec (h : σ ≤ π) (x : D.image A π K) :
    x.val = (D.R A K).display.P π σ • (D.divided A π σ h K x).val := by
  obtain ⟨y,rfl⟩ := (D.chart A π K).surjective x
  simp only [divided,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    chart_apply,Matrix.mulVecLin_apply]
  rw [D.transition A π σ h,smul_mulVec,Matrix.mulVec_mulVec]

theorem divided_injective (h : σ ≤ π) :
    Function.Injective (D.divided A π σ h K) := by
  intro x y hxy
  apply Subtype.ext
  rw [D.divided_spec A π σ h x,D.divided_spec A π σ h y,hxy]

theorem divided_comp (τ : Part s) (h : σ ≤ π) (k : τ ≤ σ) (x : D.image A π K) :
    D.divided A σ τ k K (D.divided A π σ h K x) =
      D.divided A π τ (k.trans h) K x := by
  let R := (D.R A K).display
  have e := D.divided_spec A π τ (k.trans h) x
  rw [D.divided_spec A π σ h x,D.divided_spec A σ τ k,
    smul_smul,← R.cocycle π σ τ h k] at e
  apply Subtype.ext
  funext w
  exact mul_left_cancel₀ (R.nonvanish π τ (k.trans h)) (congrFun e w)

/-- All-row divisibility with a unique target vector actually in
the finer spline image. The spline lifting that vector need not be unique. -/
theorem unique_quotient (hg : Function.Surjective g.tag) (h : σ ≤ π)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl (g.graph (Setoid.comap D.c π)) f) :
    ∃! y : A.Word → MvPolynomial T K,
      (∃ z, A.Spl (g.graph (Setoid.comap D.c σ)) z ∧ g.project A z = y) ∧
        g.project A f = (D.R A K).display.P π σ • y := by
  let x : D.image A π K := ⟨g.project A f,(D.image_iff A π hg _).mpr ⟨f,hf,rfl⟩⟩
  let y := D.divided A π σ h K x
  refine ⟨y.val,⟨(D.image_iff A σ hg _).mp y.property,D.divided_spec A π σ h x⟩,?_⟩
  intro u hu
  have he := hu.2.symm.trans (D.divided_spec A π σ h x)
  funext w
  exact mul_left_cancel₀ ((D.R A K).display.nonvanish π σ h) (congrFun he w)

end Setting
end Grid

end Cumulants

end
end CommutingLifts

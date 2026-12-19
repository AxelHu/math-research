import ProductFibres.CoordinateNormalRank
import ProductFibres.PinEquationJacobian
import Mathlib.Tactic

/-! Choose one global pin-coordinate chart for each permitted coordinate
minor, rather than a separate chart for each pin that could not be counted. -/
noncomputable section
namespace ProductFibres.PinCoordinateCharts
open Set Module MeasureTheory PinEquationJacobian ImplicitPinCharts CoordinateNormalRank
open scoped NNReal
variable {X V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {k : ℕ}

abbrev FreePin (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  Fin (finrank ℝ V-k)→ℝ

theorem exists_global_pin_chart (J : (Fin k→ℝ)→L[ℝ] V) (hJ : Function.Injective J) :
    ∃ e : (FreePin V k × (Fin k→ℝ)) ≃L[ℝ] V,∀ u,e (0,u)=J u := by
  let A := J.toLinearMap.range
  obtain ⟨B,hB⟩ := Submodule.exists_isCompl A
  have hA : finrank ℝ A=k := by
    rw [LinearMap.finrank_range_of_inj (f:=J.toLinearMap) hJ,Module.finrank_fin_fun]
  have hSum := Submodule.finrank_add_eq_of_isCompl hB
  have hDim : finrank ℝ (FreePin V k)=finrank ℝ B := by
    rw [Module.finrank_fin_fun]
    omega
  let d : FreePin V k ≃L[ℝ] B := ContinuousLinearEquiv.ofFinrankEq hDim
  let c : (Fin k→ℝ) ≃L[ℝ] A := (LinearEquiv.ofInjective J.toLinearMap hJ).toContinuousLinearEquiv
  let e := (d.prodCongr c).trans ((B.prodEquivOfIsCompl A hB.symm).toContinuousLinearEquiv)
  refine ⟨e,fun u=>?_⟩
  change (d 0:B).1+(c u:A).1=J u
  simp only [map_zero,Submodule.coe_zero,zero_add]
  rfl

omit [FiniteDimensional ℝ V] in
theorem directions_injective_of_partial_invertible
    (J : (Fin k→ℝ)→L[ℝ] V) (D : V→L[ℝ] (Fin k→ℝ))
    (h : (D.comp J).IsInvertible) : Function.Injective J := by
  obtain ⟨e,he⟩ := h
  intro x y H
  apply e.injective
  change (e : (Fin k→ℝ)→L[ℝ] (Fin k→ℝ)) x=e y
  calc
    _ = (D.comp J) x := congrArg (fun L : (Fin k→ℝ)→L[ℝ] (Fin k→ℝ)=>L x) he
    _ = (D.comp J) y := congrArg D H
    _ = _ := (congrArg (fun L : (Fin k→ℝ)→L[ℝ] (Fin k→ℝ)=>L y) he).symm

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

def pinReadout (e : (FreePin V k × (Fin k→ℝ)) ≃L[ℝ] V) :
    Free X (finrank ℝ V-k) × (Fin k→ℝ)→L[ℝ] V :=
  (e : _→L[ℝ] _).comp
    (((ContinuousLinearMap.snd ℝ X (FreePin V k)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _))

omit [FiniteDimensional ℝ V] in
theorem pinReadout_partial
    (e : (FreePin V k × (Fin k→ℝ)) ≃L[ℝ] V)
    (J : (Fin k→ℝ)→L[ℝ] V) (he : ∀ u,e (0,u)=J u)
    (U W : Fin k→V→L[ℝ] ℝ) :
    partialJacobian U W (pinReadout (X:=X) e)=
      (ContinuousLinearMap.pi (fun i=>W i-U i)).comp J := by
  ext u i
  change (W i-U i) (e (0,u))=(W i-U i) (J u)
  rw [he]

#print axioms exists_global_pin_chart
#print axioms pinReadout_partial
end ProductFibres.PinCoordinateCharts

import MovingExceptions.NullDirection
import MovingExceptions.Intrinsic

/-! Both sides of the 11 versus 12 example are expressed in the same
coefficient space. The lower charge is on every admissible defective
tangent, the upper example on every set with a null first coordinate. -/
namespace MovingExceptions.FourVariables
open Module Submodule

instance : FiniteDimensional ℝ family :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (mon exponents))

noncomputable def coefficients : (Term → ℝ) ≃ₗ[ℝ] family :=
  let L := Fintype.linearCombination ℝ (mon exponents)
  (LinearEquiv.ofInjective L
    (linearIndependent_iff_injective_fintypeLinearCombination.mp
      (mon_independent exponents injective))).trans
        (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination ℝ (mon exponents)))

theorem coefficients_observe (a : Rows) (u : Fin 3) (z : Fin 4 → ℝ) :
    (coefficients (a u)).val z = observe a z u := by
  change Fintype.linearCombination ℝ (mon exponents) (a u) z = _
  simp [observe,Fintype.linearCombination_apply,Finset.sum_apply]

theorem analytic (f) (hf : f ∈ family) : AnalyticOnNhd ℝ f Set.univ := by
  let g (_ : Fin 4) (i : Fin 21) (x : ℝ) := x ^ i.val
  have hg : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ :=
    fun _ j => analyticOnNhd_id.pow j.val
  have hle : family ≤ tensorSpace (N := fun _ => 21) g := by
    apply span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact subset_span ⟨exponents b,rfl⟩
  exact tensor_analytic (N := fun _ => 21) g hg f (hle hf)

variable {K E X : Type*}
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem eleven (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (G : X → Fin 4 → ℝ) (hG : AnalyticOnNhd ℝ G Ω) (hopen : (interior (G '' Ω)).Nonempty)
    (T : (Fin 4 → K) →ₗ[K] E) (a : Rows) (J : Submodule ℝ Rows) :
    let D := observationD Ω family analytic coefficients G hG T
    (∀ u : J, AdmissibleVelocity K D a u.val) → Defect K D a J →
    finrank K (rowSpace K D a) < finrank K T.range → finrank ℝ J ≤ 136 := by
  intro D vel bad hl
  have hd := intrinsic_price Ω ho hc drop monotone_drop family closed analytic size_bound
    coefficients G hG hopen T a J (s := 4) (b := 11)
    (by simpa using charge_eleven) vel bad (by
      rw [Fintype.card_fin]
      change 4 ≤ finrank K T.range - finrank K (rowSpace K D a) + 3
      omega)
  change finrank ℝ J + 11 ≤ finrank ℝ Rows at hd
  rw [chart_dimensions.1] at hd
  omega

end MovingExceptions.FourVariables

import PeakFlat.ArrayFiniteMixture
import PeakFlat.StoppedShiftLaw
import Mathlib.Tactic

/-! The genuine normalized arrays satisfy a measure identity at the
first-stopped transition, not only the signed cutoff transport identity. -/
noncomputable section
namespace PeakFlat.ActualArrayRecursion
open MeasureTheory Measure Set Finset Module Metric
open ActualFourierLaw LowPassSchwartz ActualArray AffineWindowLaw ArrayFiniteMixture
open StoppedShiftLaw StoppedArrayTransport ActualStoppedLaw
open scoped RealInnerProductSpace ENNReal

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
local instance : DecidableEq I := Classical.decEq I
variable {J : I→Type*} [∀ i,Fintype (J i)]

theorem arrayLaw_eq_actual_finite_mixture
    (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
    (p : ∀ i,J i→ℝ) (w : ∀ i,J i→W) (child : ∀ i,J i→V→L[ℝ] W)
    (ρ : ℝ) (hp : ∀ i j,0≤p i j)
    (h : ∀ i,ν.map (L i)=∑ j,ENNReal.ofReal (p i j) • scaleTranslate (ν.map (child i j)) ρ (w i j)) :
    arrayLaw ν L =
      ∑ f : (∀ i,J i),ENNReal.ofReal (∏ i,p i (f i)) •
        scaleTranslate (arrayLaw ν (fun i=>child i (f i))) ρ (∑ i,w i (f i)) := by
  classical
  have hf (D : V→L[ℝ] W) (ξ : W) : fourier (ν.map D) ξ=fourier ν (D.adjoint ξ) := by
    rw [fourier_eq_integral,fourier_eq_integral,integral_map D.continuous.measurable.aemeasurable
      (phase_measurable ξ).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by simp only [phase,D.adjoint_inner_right])
  have H (i : I) (ξ : W) :
      fourier ν ((L i).adjoint ξ)=
        ∑ j,(p i j:ℂ)*phase ξ (w i j)*fourier ν ((child i j).adjoint (ρ • ξ)) := by
    letI (j : J i) : IsProbabilityMeasure (ν.map (child i j)) :=
      isProbabilityMeasure_map (child i j).continuous.measurable.aemeasurable
    calc
      _ = fourier (ν.map (L i)) ξ := (hf (L i) ξ).symm
      _ = ∑ j,(p i j:ℂ)*phase ξ (w i j)*fourier (ν.map (child i j)) (ρ • ξ) :=
        fourier_scaleTranslate_mixture univ (p i) (fun j=>ν.map (child i j))
          (ν.map (L i)) (w i) (fun j _=>hp i j) ρ (h i) ξ
      _ = _ := Finset.sum_congr rfl (fun j _=>congrArg (fun z=>(p i j:ℂ)*phase ξ (w i j)*z) (hf (child i j) (ρ • ξ)))
  let τ (f : ∀ i,J i) := arrayLaw ν (fun i=>child i (f i))
  let c (f : ∀ i,J i) := ∏ i,p i (f i)
  let W' (f : ∀ i,J i) := ∑ i,w i (f i)
  let μ' := ∑ f : (∀ i,J i),ENNReal.ofReal (c f) • scaleTranslate (τ f) ρ (W' f)
  letI (f : ∀ i,J i) : IsFiniteMeasure (scaleTranslate (τ f) ρ (W' f)) :=
    isFiniteMeasure_map (τ f) _
  letI (f : ∀ i,J i) : IsFiniteMeasure (ENNReal.ofReal (c f) • scaleTranslate (τ f) ρ (W' f)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  letI : IsFiniteMeasure μ' := inferInstanceAs (IsFiniteMeasure
    (∑ f : (∀ i,J i),ENNReal.ofReal (c f) • scaleTranslate (τ f) ρ (W' f)))
  have hFin (ξ : W) : fourier (arrayLaw ν L) ξ=fourier μ' ξ :=
    (arrayLaw_fourier_finite_mixture ν L p w child ρ H ξ).trans
      (fourier_scaleTranslate_mixture univ c τ μ' W'
        (fun f _ => Finset.prod_nonneg (fun i _=>hp i (f i))) ρ rfl ξ).symm
  change arrayLaw ν L=μ'
  apply Measure.ext_of_charFun
  funext ξ
  specialize hFin ((2*Real.pi)⁻¹ • ξ)
  simpa only [ActualFourierLaw.fourier,smul_smul,mul_inv_cancel₀ (show (2*Real.pi)≠0 by positivity),one_smul] using hFin

theorem first_stopped_array_measure {M : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) {ρ : ℝ} (hρ : 0<ρ) :
    let row := prefixRows p A w r L initial N ρ
    let J' (i : I) := Fin (row i).length
    arrayLaw ν L =
      ∑ f : (∀ i,J' i),ENNReal.ofReal (∏ i,((row i).get (f i)).1.toReal) •
        scaleTranslate (arrayLaw ν (fun i=>ρ⁻¹ • ((row i).get (f i)).2.linear)) ρ
          (∑ i,((row i).get (f i)).2.offset) := by
  dsimp only
  let row := prefixRows p A w r L initial N ρ
  let J' (i : I) := Fin (row i).length
  let q (i : I) (j : J' i) := ((row i).get j).1.toReal
  let C (i : I) (j : J' i) := ρ⁻¹ • ((row i).get j).2.linear
  let D (i : I) (j : J' i) := ((row i).get j).2.offset
  refine arrayLaw_eq_actual_finite_mixture ν L q D C ρ (fun _ _=>ENNReal.toReal_nonneg) (fun i=>?_ )
  rw [←prefixRows_mixture ν p A w r hν L initial N ρ i]
  apply Finset.sum_congr rfl
  intro j _
  have hTop : ((row i).get j).1≠⊤ :=
    prefixRows_weight_ne_top p A w r L initial N ρ i hp _ (List.get_mem (row i) j)
  rw [show ENNReal.ofReal (q i j)=((row i).get j).1 by exact ENNReal.ofReal_toReal hTop]
  congr 1
  rw [scaleTranslate,Measure.map_map (by fun_prop) (C i j).continuous.measurable]
  congr 1
  funext x
  change ((row i).get j).2.linear x+((row i).get j).2.offset=
    ρ • (ρ⁻¹ • ((row i).get j).2.linear x)+((row i).get j).2.offset
  rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]

omit [FiniteDimensional ℝ W] in
theorem scaleTranslate_apply_closedBall (μ : Measure W) {ρ : ℝ} (hρ : 0<ρ)
    (w y : W) (r : ℝ) :
    scaleTranslate μ ρ w (closedBall y r)=μ (closedBall (ρ⁻¹ • (y-w)) (r/ρ)) := by
  rw [scaleTranslate,Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet]
  congr 1
  ext x
  simp only [Set.mem_preimage,mem_closedBall,dist_eq_norm]
  have he : ρ • (x-ρ⁻¹ • (y-w))=ρ • x+w-y := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
    abel
  rw [←he,norm_smul,Real.norm_of_nonneg hρ.le,le_div_iff₀ hρ,mul_comm]

/-- The first-prefix recursion applied to an actual closed ball, with
the precise radius and translated center used by the barrier iteration. -/
theorem first_stopped_smallBall {M : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (y : W) (s : ℝ) :
    let row := prefixRows p A w r L initial N ρ
    let J' (i : I) := Fin (row i).length
    (arrayLaw ν L).real (closedBall y s)=
      ∑ f : (∀ i,J' i),(∏ i,((row i).get (f i)).1.toReal) *
        (arrayLaw ν (fun i=>ρ⁻¹ • ((row i).get (f i)).2.linear)).real
          (closedBall (ρ⁻¹ • (y-∑ i,((row i).get (f i)).2.offset)) (s/ρ)) := by
  dsimp only
  rw [Measure.real,first_stopped_array_measure ν p A w r hp hν L initial N hρ,Measure.finset_sum_apply]
  let row := prefixRows p A w r L initial N ρ
  let J' (i : I) := Fin (row i).length
  let q (f : ∀ i,J' i) := ∏ i,((row i).get (f i)).1.toReal
  let μ (f : ∀ i,J' i) := arrayLaw ν (fun i=>ρ⁻¹ • ((row i).get (f i)).2.linear)
  let O (f : ∀ i,J' i) := ∑ i,((row i).get (f i)).2.offset
  change (∑ f : (∀ i,J' i),(ENNReal.ofReal (q f) • scaleTranslate (μ f) ρ (O f)) (closedBall y s)).toReal=_
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro f _
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg)),scaleTranslate_apply_closedBall _ hρ]
    rfl
  · intro f _
    rw [Measure.smul_apply,smul_eq_mul,scaleTranslate_apply_closedBall _ hρ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

#print axioms first_stopped_smallBall
#print axioms arrayLaw_eq_actual_finite_mixture
#print axioms first_stopped_array_measure
#print axioms scaleTranslate_apply_closedBall
end PeakFlat.ActualArrayRecursion

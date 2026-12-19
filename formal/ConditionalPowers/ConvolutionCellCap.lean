import ConditionalPowers.OriginalCellLaw
import ConditionalPowers.StoppedFloorCells
import ConditionalPowers.OrthogonalChartBalls
import ConditionalPowers.FixedKernelFrame
import ConditionalPowers.PhysicalJointRows

/-! Conversion to convolution powers on the original probability space. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace ConditionalPowers.CellPower
open StoppedFloorCells StoppedCellWeights StoppedActiveCells PhysicalJointRows
  PowerExpansion DyadicEnergy
variable {X W F : Type*} [MeasurableSpace X] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

/-- Retained conditional laws are tested in the original Euclidean space.
Their cap follows from atomic tuple bounds in orthonormal coordinates. -/
theorem of_finite [DecidableEq W] {k l : ℕ} (μ : Measure X) [IsFiniteMeasure μ] (Tm : X → W)
    (hf : Measurable Tm) (P : F →L[ℝ] E k) (hs : Function.Surjective P)
    (hdim : Module.finrank ℝ F = k+l) (Z : W → F) (bad : Finset W)
    (M : ℝ) (q : ℕ) (K : ℝ≥0∞)
    (hgood :
      let p₀ := fun w => μ.real (Tm ⁻¹' {w})
      let h := fun w => if w ∈ bad then 0 else p₀ w
      let lab := label (fun w => M • P (Z w))
      ∀ c, let A₀ := active lab h c
           let pc := fun i:A₀ => kept lab p₀ h c i.val
           ∀ Tr : F →L[ℝ] E l, (∀ x, ‖Tr x‖ = ‖P.ker.orthogonalProjection x‖) →
             ∀ y, atomic (fun v : Fin q → A₀ => ENNReal.ofReal (powerWeight pc v))
               (powerPosition (fun i : A₀ => Tr (Z i.val))) (closedBall y M⁻¹) ≤ K) :
    let I₀ := fun x => StoppedFloorCells.tag (M • P (Z (Tm x)))
    ∀ c : Fin k → ℤ, 0 < μ.real (I₀ ⁻¹' {c}) →
      let retained := ((ProbabilityTheory.cond μ (I₀ ⁻¹' {c})).restrict
        (Tm ⁻¹' (bad:Set _)ᶜ)).map (fun x => (P.ker.orthogonalProjection (Z (Tm x)) : F))
      ∀ y:F, convolutionPower retained q (closedBall y M⁻¹) ≤ K := by
  classical
  intro I₀ c hc retained y
  let Y := fun w => M • P (Z w)
  let lab := label Y
  have hc' : c ∈ labels Y := by
    have hne : (I₀ ⁻¹' {c}).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, measureReal_empty] at hc
      exact lt_irrefl _ hc
    obtain ⟨x,hx⟩ := hne
    exact (show I₀ x = c from hx) ▸ (lab (Tm x)).property
  let j : labels Y := ⟨c,hc'⟩
  have hcell : I₀ ⁻¹' {c} = (lab ∘ Tm) ⁻¹' {j} := by
    ext x
    change I₀ x = c ↔ lab (Tm x) = j
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let p₀ := fun w => μ.real (Tm ⁻¹' {w})
  let h := fun w => if w ∈ bad then 0 else p₀ w
  let A₀ := active lab h j
  let pc := fun i:A₀ => kept lab p₀ h j i.val
  let T₀ := P.ker.subtypeL.comp P.ker.orthogonalProjection
  have hpc : ∀ i, 0 ≤ pc i :=
    fun i => kept_nonneg lab p₀ h (fun _ => measureReal_nonneg)
      (fun _ => ite_nonneg le_rfl measureReal_nonneg) j i.val
  have heq : retained = atomic (fun i:A₀ => ENNReal.ofReal (pc i)) (fun i:A₀ => T₀ (Z i.val)) := by
    dsimp only [retained]
    rw [hcell]
    rw [hcell] at hc
    exact CellPower.conditional_law μ Tm hf lab j hc bad (fun w => T₀ (Z w))
  rw [heq, CellPower.atomic_power pc hpc]
  have hdim' : Module.finrank ℝ P.ker = l := by
    have hK' : Module.finrank ℝ (E k) = k := finrank_euclideanSpace_fin
    rw [FixedKernelFrame.dimension P hs,hdim,hK']
    omega
  let B₀ := (stdOrthonormalBasis ℝ P.ker).reindex (finCongr hdim')
  let e₀ : P.ker ≃ₗᵢ[ℝ] E l := B₀.repr
  let Tr := e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp P.ker.orthogonalProjection
  have hTr : ∀ x, ‖Tr x‖ = ‖P.ker.orthogonalProjection x‖ := fun _ => e₀.norm_map _
  exact OrthogonalChartBalls.atomic_power q
    (fun u:Fin q→A₀ => ENNReal.ofReal (powerWeight pc u)) (fun i:A₀ => Z i.val)
    Tr T₀ (fun x => (hTr x).symm) M⁻¹ _ (hgood j Tr hTr) y

#print axioms of_finite
end ConditionalPowers.CellPower

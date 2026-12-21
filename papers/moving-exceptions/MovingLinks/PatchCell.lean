import MovingLinks.AveragedPower
import MovingExceptions.MotionPatch

/-! A single parameter cell inside an analytic rectangle. The
matrix field may be arbitrary outside the rectangle. No global
regularity is assumed and all strip and continuation tests are
discharged here. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Set Module Function MovingExceptions.Strips MovingExceptions.Motion
open scoped ENNReal

variable {E X Y : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [CompleteSpace X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] {k d m : ℕ}
  [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]
  {P : E × Y → X →L[ℝ] Target k} {ν : Measure Y} {S : Set E} {T : Set Y}
  {A B L τ B₀ W K K' η a : ℝ} {H : ℝ≥0∞}
  {ρ : Measure X} {g : Target k → ℂ} {O : Set (X →L[ℝ] Target k)}

universe uAddr uWord

set_option maxHeartbeats 390000 in
theorem patch_cell (hp : Patch P ν m S T A B L τ) (hS : MeasurableSet S)
    (hd : m = finrank ℝ E - (d-1))
    (hgain : CellEstimate.{_,_,0,0,uAddr,uWord} E (Fin m) (Fin (finrank ℝ X)) d A B B₀ (B*W) L K τ L K' η ρ g O a H)
    {Ω : Type uAddr} {ι : Type uWord} [MeasurableSpace Ω] [Fintype ι]
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (f : Ω → Y) (hf : AEMeasurable f ξ) (he : ξ.map f = ν)
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ univ ≤ 1)
    (C : ι → Set Ω) (hcyl : ∀ i, MeasurableSet (C i)) (hdis : Pairwise (Disjoint on C))
    (M : ℝ) (hM : 1 ≤ M) (cell : Set E) (hcell : MeasurableSet cell) (hs : cell ⊆ S)
    (hsupp : ∀ᵐ b ∂μ, b ∈ cell) (b : E) (hb : b ∈ S) (hsize : ∀ c ∈ cell, ‖c-b‖ ≤ B₀*M⁻¹)
    (hflat : Flat μ d (M^2)⁻¹ (M^(-η)))
    (F : ι → X ≃L[ℝ] X) (hF : ∀ i, ‖(F i).symm.toContinuousLinearMap‖ ≤ K)
    (hF' : ∀ i, ‖(F i).toContinuousLinearMap‖ ≤ K')
    (x : ι → Y) (hx : ∀ i, x i ∈ T) (hT : ∀ i, MapsTo f (C i) T)
    (hdiam : ∀ i, ∀ z ∈ C i, ‖f z-x i‖ ≤ W*M⁻¹)
    (hO : ∀ i, (P (b,x i)).comp (F i).toContinuousLinearMap ∈ O) :
    ∑ i, ξ (C i) * (∫⁻ c, band ρ g M ((P (c,x i)).comp (F i).toContinuousLinearMap) ∂μ) ≤
      H * ENNReal.ofReal (M^(-a)) := by
  classical
  obtain ⟨u,hu,hframe⟩ := choose_frames (E:=E) m
  let R (i) := S.piecewise (fun c => P (c,x i)) 0
  have hR (i) : Measurable (R i) := by
    have z : ContinuousOn (fun c => P (c,x i)) S :=
      hp.analytic.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨h,hx i⟩)
    exact z.measurable_piecewise continuous_zero.continuousOn hS
  have e (i) (c) (hc : c ∈ S) : R i c = P (c,x i) := piecewise_eq_of_mem _ _ _ hc
  let Q := fun i => part P (b,x i)
  let V := fun z => tests P (b,f z)
  have h0 : ξ.real univ ≤ 1 := by simp
  have hbase (i) : base (R i) b (F i) ∈ O := by rw [base,e _ _ hb]; exact hO i
  have hs' (i) : C i ⊆ f ⁻¹' T := fun _ hz => hT i hz
  have ht (i) (c) (hc : c ∈ cell) : ‖R i c-R i b-Q i (c-b)‖ ≤ L*‖c-b‖^2 := by
    rw [e i _ hb,e i _ (hs hc)]
    exact hp.remainder _ (hx i) _ hb _ (hs hc)
  have hn (i) (z) (hz : z ∈ C i) (j) : ∃ v, R i b v = 0 ∧ ‖v‖ ≤ 1 ∧
      ‖V z j-(Q i).flip v‖ ≤ B*W*M⁻¹ := by
    obtain ⟨v,hv,hv',hd'⟩ := hp.continuation b hb _ (hx i) _ (hT i hz) j
    rw [e _ _ hb,mul_assoc]
    exact ⟨v,hv,hv',hd'.trans (mul_le_mul_of_nonneg_left (hdiam i z hz) hp.bound)⟩
  have hl (n : ℕ) (hn : n < d) (J : Submodule ℝ E) (hJ : finrank ℝ J = finrank ℝ E - n) :
      Sublevel ξ (f ⁻¹' T) (fun y => minors (columns (fun z => coords (V y z)) (u J))) A τ :=
    (hp.small b hb (u J) (hframe J (by omega))).pull hf he (fun _ h => h)
  have hq (i) : ‖Q i‖ ≤ L := hp.first (b,x i) ⟨hb,hx i⟩
  have hv (z) (hz : z ∈ f ⁻¹' T) (j) : ‖V z j‖ ≤ B := hp.rows (b,f z) ⟨hb,hz⟩ j
  have h := hgain ξ μ (f ⁻¹' T) C M cell b R F Q V u hμ h0 hcyl hdis hs'
    hM hcell hsupp hsize hflat hF hF' hq hR hbase ht hv hn hu hl
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun v : ℝ≥0∞ => ξ (C i) * v)
  apply lintegral_congr_ae
  filter_upwards [hsupp] with c hc
  simp only [base,e i _ (hs hc)]

#print axioms patch_cell
end MovingLinks

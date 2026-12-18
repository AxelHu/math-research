import ConditionalPowers.BandDeletion
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Mixing the projected cells costs their original probabilities,
not their number. The deleted positive part costs its own mass
times the fixed kernel norm. -/
noncomputable section
namespace ConditionalPowers.BandFiniteMixture
open MeasureTheory Set Metric LocalizedTail BandDeletion
open scoped ENNReal
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [Fintype I] in
theorem band_norm_smul (g : V→ℂ) (μ : Measure V) {w : ℝ≥0∞} (hw : w<∞) :
    bandNorm g (w • μ)=w*bandNorm g μ := by
  unfold bandNorm
  calc
    _ = ∫⁻ x : V, w * ‖smoothed g μ x‖ₑ := by
      apply lintegral_congr
      intro x
      unfold smoothed
      rw [integral_smul_measure]
      let z : ℂ := ∫ y, g (x-y) ∂μ
      change ‖w.toReal • z‖ₑ = w*‖z‖ₑ
      have hz : ‖w.toReal • z‖ = w.toReal * ‖z‖ := by
        change ‖(w.toReal:ℂ)*z‖ = _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      calc
        _ = ENNReal.ofReal ‖w.toReal • z‖ := (ofReal_norm_eq_enorm _).symm
        _ = _ := by
          rw [hz,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw.ne,
            ofReal_norm_eq_enorm]
    _ = _ := lintegral_const_mul' _ _ hw.ne

omit [Fintype I] in
theorem sum_band_norm (g : V→ℂ) (hg : Measurable g) (B : ℝ) (hB : ∀ x,‖g x‖≤B)
    (μ : I→Measure V) (hμ : ∀ i,IsFiniteMeasure (μ i)) (S : Finset I) :
    bandNorm g (∑ i∈S,μ i)≤∑ i∈S,bandNorm g (μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bandNorm,smoothed]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    letI := hμ i
    letI : IsFiniteMeasure (∑ j∈s,μ j) := ⟨by
      rw [Measure.finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr (fun j _=>(hμ j).measure_univ_lt_top)⟩
    exact (bandNorm_add g hg B hB (μ i) (∑ j∈s,μ j)).trans (add_le_add le_rfl ih)

theorem weighted_cell_band_average {U : Type*} [MeasurableSpace U] (σ : Measure U)
    (g : V→ℂ) (hg : Measurable g) (B : ℝ) (hB : ∀ x,‖g x‖≤B)
    (μ : I→U→Measure V) (hμ : ∀ i u,IsFiniteMeasure (μ i u))
    (w : I→ℝ≥0∞) (hw : ∀ i,w i<∞) (hW : ∑ i,w i≤1)
    (hm : ∀ i, AEMeasurable (fun u=>bandNorm g (μ i u)) σ)
    (A : ℝ≥0∞) (hA : ∀ i,(∫⁻ u,bandNorm g (μ i u) ∂σ)≤A) :
    (∫⁻ u,bandNorm g (∑ i,w i • μ i u) ∂σ)≤A := by
  have hPt (u : U) :
      bandNorm g (∑ i,w i • μ i u)≤∑ i,w i*bandNorm g (μ i u) := by
    have hFinite (i : I) : IsFiniteMeasure (w i • μ i u) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (hw i) (hμ i u).measure_univ_lt_top⟩
    refine (sum_band_norm g hg B hB _ hFinite Finset.univ).trans_eq ?_
    exact Finset.sum_congr rfl (fun i _=>band_norm_smul g (μ i u) (hw i))
  calc
    _ ≤ ∫⁻ u,∑ i,w i*bandNorm g (μ i u) ∂σ := lintegral_mono hPt
    _ = ∑ i,w i*(∫⁻ u,bandNorm g (μ i u) ∂σ) := by
      rw [lintegral_finset_sum' _ (fun i _=>aemeasurable_const.mul (hm i))]
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_const_mul'' _ (hm i)
    _ ≤ ∑ i,w i*A := Finset.sum_le_sum fun i _=>mul_le_mul_right (hA i) _
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left' hW

omit [Fintype I] in
/-- The averaged band integrand is measurable for an actual moving
pushforward of a fixed cell law; no measurability hypothesis on a
measure-valued family is needed. -/
theorem band_norm_moving_map {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (g : V→ℂ) (hg : Measurable g)
    (F : U×X→V) (hF : Measurable F) :
    Measurable (fun u=>bandNorm g (μ.map fun x=>F (u,x))) := by
  let C (p : (U×V)×X) : ℂ := g (p.1.2-F (p.1.1,p.2))
  have hC : Measurable C :=
    hg.comp ((measurable_snd.comp measurable_fst).sub
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hS : Measurable (fun p : U×V=>∫ x,C (p,x) ∂μ) :=
    (hC.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have he (u : U) (y : V) : smoothed g (μ.map fun x=>F (u,x)) y=∫ x,C ((u,y),x) ∂μ := by
    unfold smoothed
    have hf : Measurable (fun x=>F (u,x)) := hF.comp (measurable_const.prodMk measurable_id)
    exact integral_map hf.aemeasurable (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  simp only [bandNorm, he]
  exact hS.enorm.lintegral_prod_right'

/-- Average physical error of the exact positive split into weighted
normalized cells and a deleted positive measure. -/
theorem weighted_cells_with_deletion {U : Type*} [MeasurableSpace U] (σ : Measure U)
    (g : V→ℂ) (hg : Measurable g) (B : ℝ) (hB : ∀ x,‖g x‖≤B)
    (a : ℝ) (ha : 0<a) (μ : I→U→Measure V) (hμ : ∀ i u,IsFiniteMeasure (μ i u))
    (w : I→ℝ≥0∞) (hw : ∀ i,w i<∞) (hW : ∑ i,w i≤1)
    (ν : U→Measure V) (hν : ∀ u,IsFiniteMeasure (ν u))
    (hm : ∀ i, AEMeasurable (fun u=>bandNorm (dilated g a) (μ i u)) σ)
    (hνm : AEMeasurable (fun u=>ν u univ) σ)
    (A D : ℝ≥0∞) (hA : ∀ i,(∫⁻ u,bandNorm (dilated g a) (μ i u) ∂σ)≤A)
    (hD : (∫⁻ u,ν u univ ∂σ)≤D) :
    (∫⁻ u,bandNorm (dilated g a) ((∑ i,w i • μ i u)+ν u) ∂σ)≤
      A+(∫⁻ z,‖g z‖ₑ)*D := by
  let F (u : U) : Measure V := ∑ i,w i • μ i u
  let G : ℝ≥0∞ := ∫⁻ z,‖g z‖ₑ
  have HF (u : U) : IsFiniteMeasure (F u) := ⟨by
    dsimp only [F]
    rw [Measure.finset_sum_apply]
    refine ENNReal.sum_lt_top.mpr (fun i _=>?_ )
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hw i) (hμ i u).measure_univ_lt_top⟩
  have hg' : Measurable (dilated g a) :=
    measurable_const.mul (hg.comp (measurable_const.smul measurable_id))
  have hB' (x : V) : ‖dilated g a x‖≤|a^Module.finrank ℝ V| * B := by
    rw [dilated,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have hPt (u : U) : bandNorm (dilated g a) (F u+ν u)≤bandNorm (dilated g a) (F u)+G*ν u univ := by
    letI := HF u
    letI := hν u
    exact positive_deletion_cost g hg B hB (F u) (ν u) ha
  have hAvg : (∫⁻ u,bandNorm (dilated g a) (F u) ∂σ)≤A :=
    weighted_cell_band_average σ _ hg' _ hB' μ hμ w hw hW hm A hA
  have hDm : AEMeasurable (fun u=>G*ν u univ) σ :=
    aemeasurable_const.mul hνm
  change (∫⁻ u,bandNorm (dilated g a) (F u+ν u) ∂σ)≤A+G*D
  calc
    _ ≤ ∫⁻ u,bandNorm (dilated g a) (F u)+G*ν u univ ∂σ := lintegral_mono hPt
    _ = (∫⁻ u,bandNorm (dilated g a) (F u) ∂σ)+G*(∫⁻ u,ν u univ ∂σ) := by
      rw [lintegral_add_right' _ hDm,lintegral_const_mul'' _ hνm]
    _ ≤ _ := add_le_add hAvg (mul_le_mul_right hD _)

#print axioms band_norm_smul
#print axioms sum_band_norm
#print axioms weighted_cell_band_average
#print axioms weighted_cells_with_deletion
#print axioms band_norm_moving_map

end ConditionalPowers.BandFiniteMixture

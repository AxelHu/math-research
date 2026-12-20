import MobiusOverlaps.Uniform

/-! A bounded change of reference and a finite mixture of reference
experiments. The mixture weights may change with the index. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MobiusOverlaps.Cuts

variable {X ι J : Type*} [MeasurableSpace X] {P Q R : ι → Measure X}

theorem Uniformly.dominated (h : Uniformly P Q) {C : ℝ} (hc : 1 ≤ C)
    (dom : ∀ i, R i ≤ ENNReal.ofReal C • Q i) : Uniformly P R := by
  apply h.trans
  intro η _
  refine ⟨C,hc,fun i f _ _ => ?_⟩
  refine (lintegral_mono' (dom i) (le_refl f)).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  exact le_self_add

theorem Uniformly.mixture [Fintype J] {refs : J → ι → Measure X}
    (h : ∀ j, Uniformly P (refs j))
    (weight : ι → J → ℝ≥0∞) (total : ∀ i, ∑ j, weight i j = 1) :
    Uniformly P (fun i => ∑ j, weight i j • refs j i) := by
  intro η hη
  choose d a b using fun j => h j η hη
  have pos (j) : 0 ≤ d j := zero_le_one.trans (a j)
  let D := 1+∑ j, d j
  have bound (j) : d j ≤ D :=
    (Finset.single_le_sum (f := d) (fun k _ => pos k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨D,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => pos j),fun i f hf one => ?_⟩
  rw [lintegral_finset_sum_measure]
  let t := ENNReal.ofReal D * (∫⁻ x, f x ∂P i) + ENNReal.ofReal η
  refine le_trans (b := ∑ j, weight i j * t) (Finset.sum_le_sum fun j _ => ?_) ?_
  · rw [lintegral_smul_measure,smul_eq_mul]
    have hj : (∫⁻ x, f x ∂refs j i) ≤ t := by
      refine (b j i f hf one).trans ?_
      unfold t
      gcongr
      exact bound j
    gcongr
  · rw [←Finset.sum_mul,total,one_mul]

end MobiusOverlaps.Cuts

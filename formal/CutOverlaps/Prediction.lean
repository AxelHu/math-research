import CutOverlaps.Conditional
import CutOverlaps.Gibbs

/-! Predicting a refinement on a smaller event from its original
coarse label. The same inequality yields monotonicity under
conditioning by any additional finite partition. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

theorem relative_row {I : Type*} (t : Finset I) {w q : I → ℝ} {a b : ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (ha : ∑ i ∈ t, w i = a)
    (le : ∀ i ∈ t, w i ≤ q i) (hb : ∑ i ∈ t, q i = b) :
    ∑ i ∈ t, w i * (bits (w i) - bits a) ≤
      ∑ i ∈ t, w i * (bits (q i) - bits b) := by
  have hq : ∀ i ∈ t, 0 ≤ q i := fun i h => (hw i h).trans (le i h)
  have h : 0 ≤ b := hb ▸ Finset.sum_nonneg hq
  have one : ∑ i ∈ t, (q i / b) ≤ 1 := by
    rw [←Finset.sum_div,hb]
    rcases h.eq_or_lt with rfl|p
    · simp
    rw [div_self p.ne']
  have pos : ∀ i ∈ t, 0 < w i → 0 < q i / b := by
    intro i hi pw
    have p := pw.trans_le (le i hi)
    exact div_pos p (p.trans_le ((Finset.single_le_sum hq hi).trans_eq hb))
  refine (gibbs_row t hw ha (fun i hi => div_nonneg (hq i hi) h) one pos).trans_eq ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (hw i hi).eq_or_lt with z|p
  · rw [←z,zero_mul,zero_mul]
  have v := p.trans_le (le i hi)
  have u := v.trans_le ((Finset.single_le_sum hq hi).trans_eq hb)
  rw [bits,bits,bits,Real.log_div v.ne' u.ne']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C : Cells Ω} {B D : Set Ω}

theorem predict (hB : MeasurableSet B) (hD : MeasurableSet D) (sub : B ⊆ D)
    (X : Cells Ω) (refineC : Y.refines C) :
    entropy μ B X Y ≤ ∫ x in B, score μ D X C x ∂μ := by
  rw [entropy,Y.integral_sum μ hB (score_integrable μ B X Y),
    Y.integral_sum μ hB (score_integrable μ D X C)]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨y,hy⟩ := Y.represented hU
  have hT := hB.inter (Y.part_meas hU)
  have inc : U ⊆ C.atPoint y := hy ▸ refineC y
  have same : ∀ x ∈ B ∩ U, C.atPoint x = C.atPoint y := fun _ h => C.stable (inc h.2)
  rw [own_row μ X Y hB hU,score_row μ X C hT D (C.atPoint y) same]
  exact relative_row X.parts (fun _ _ => measureReal_nonneg) (X.mass_sum μ hT)
    (fun _ _ => measureReal_mono (inter_subset_inter (inter_subset_inter sub inc) Subset.rfl))
    (X.mass_sum μ (hD.inter (C.meas y)))

theorem entropy_mono (hB : MeasurableSet B) (X : Cells Ω) (refineC : Y.refines C) :
    entropy μ B X Y ≤ entropy μ B X C := predict μ hB hB Subset.rfl X refineC

theorem gain (hB : MeasurableSet B) (X Y Z R : Cells Ω)
    (rY : R.refines Y) (rX : R.refines X) :
    entropy μ B X Y ≤ entropy μ B X (Y.pair Z) +
      (entropy μ B Z Y - entropy μ B Z R) := by
  have h := entropy_mono μ hB Z (rY.pair rX)
  linarith only [h,balance μ B X Y Z]

end CutOverlaps.Cells

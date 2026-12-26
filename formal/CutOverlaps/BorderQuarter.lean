import CutOverlaps.JunctionMoments
import CutOverlaps.JunctionOrthogonal

/-! Lower bounds for all stationary cut laws with infinitely many positive states.
The extended-valued limits do not require any boundedness of the weak tail. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {A : Type*} [MeasurableSpace A] (p : Law A)

theorem centered_frequent (inf : p.active.Infinite) {c : ℝ} (hc : c < 1/4) :
    ∃ᶠ t in atTop, c < Tail.profile (joint p.μ 0) (Tail.centered (h p)) t := by
  obtain ⟨b,cb,hb⟩ := exists_between hc
  have l : Tendsto (fun t : ℝ => (1 - t⁻¹)^2 * b) atTop (𝓝 b) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).pow 2).mul_const b
  apply frequently_atTop.mpr
  intro T
  obtain ⟨t,ht,bt,gt,tt⟩ := ((frequent p inf hb).and_eventually
    ((l.eventually (lt_mem_nhds cb)).and
      ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (T+1))))).exists
  refine ⟨t-1,by linarith,?_⟩
  have cut : {x | t < h p x} ⊆ {x | t-1 < Tail.centered (h p) x} :=
    fun x hx => (sub_lt_sub_right hx (1:ℝ)).trans_le (le_abs_self _)
  calc
    c < (1-t⁻¹)^2 * b := bt
    _ ≤ (1-t⁻¹)^2 * stat p t := mul_le_mul_of_nonneg_left ht.le (sq_nonneg _)
    _ = (t-1)^2 * (joint p.μ 0).real {x | t < h p x} := by
      rw [stat,←mul_assoc,←mul_pow,sub_mul,one_mul,inv_mul_cancel₀ gt.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono cut) (sq_nonneg _)

private theorem limsup_floor (f : ℝ → ℝ)
    (freq : ∀ c < (1:ℝ)/4, ∃ᶠ t in atTop, c < f t) :
    (1:ℝ≥0∞)/4 ≤ limsup (fun t => ENNReal.ofReal (f t)) atTop := by
  have e : (1:ℝ≥0∞)/4 = ENNReal.ofReal ((1:ℝ)/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
    norm_num
  rw [e]
  apply (le_limsup_iff).mpr
  intro a ha
  have fin := (ha.trans ENNReal.ofReal_lt_top).ne
  have b := (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mpr ha
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ (1:ℝ)/4)] at b
  refine (freq _ b).mono ?_
  intro t ht
  have pos := ENNReal.toReal_nonneg.trans_lt ht
  simpa only [ENNReal.ofReal_toReal fin] using (ENNReal.ofReal_lt_ofReal_iff pos).mpr ht

theorem uncentered_floor (inf : p.active.Infinite) :
    (1:ℝ≥0∞)/4 ≤ limsup (fun t => ENNReal.ofReal (stat p t)) atTop :=
  limsup_floor _ (fun _ => frequent p inf)

theorem centered_floor (inf : p.active.Infinite) :
    (1:ℝ≥0∞)/4 ≤ limsup (fun t =>
      ENNReal.ofReal (Tail.profile (joint p.μ 0) (Tail.centered (h p)) t)) atTop :=
  limsup_floor _ (fun _ => centered_frequent p inf)

theorem weak_floor (inf : p.active.Infinite) :
    (1:ℝ≥0∞)/4 ≤ ⨆ t : ℝ, ⨆ _ : 0 < t,
      ENNReal.ofReal (Tail.profile (joint p.μ 0) (Tail.centered (h p)) t) := by
  refine (centered_floor p inf).trans (limsup_le_of_le (h := ?_))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact le_iSup₂_of_le t ht le_rfl

theorem weak_floor_real (inf : p.active.Infinite)
    (bound : BddAbove (Tail.values (joint p.μ 0) (Tail.centered (h p)))) :
    1/4 ≤ Tail.weak (joint p.μ 0) (Tail.centered (h p)) := by
  by_contra! low
  obtain ⟨t,ht,pos⟩ := ((centered_frequent p inf low).and_eventually
    (eventually_gt_atTop (0:ℝ))).exists
  exact ht.not_ge (le_csSup bound ⟨t,pos,rfl⟩)

end CutOverlaps.History.Junction.Touch
end

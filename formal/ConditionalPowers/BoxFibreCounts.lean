import ConditionalPowers.CoveredSlope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! A finite-scale version of integrated slicing for conditional local
dimension. For each ambient cover we retain only those balls whose
image closure can meet the given fibre. Fubini verifies summability
of the resulting light-mass budget. -/

noncomputable section
open MeasureTheory Measure Metric Filter Topology Set Real
open scoped ENNReal NNReal

namespace ConditionalPowers.BoxFibreCounts

open Coarea CoveredSlope

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem volume_of_cover_image {k : ℕ} {s a : Set X}
    {f : X → Fin k → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f s) (ha : a⊆s)
    (z : X) {r : ℝ} (h : a⊆ball z r) :
    volume (closure (f '' a)) ≤ (2*(L:ℝ≥0∞))^k * (ENNReal.ofReal r)^k := by
  have diam : ediam a ≤ 2*ENNReal.ofReal r := by
    refine ediam_le_iff.mpr fun x hx y hy => ?_
    rw [edist_dist,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    linarith [dist_triangle_right x y z, mem_ball.mp (h hx),mem_ball.mp (h hy)]
  calc
    _ ≤ ediam (closure (f '' a)) ^ Fintype.card (Fin k) := Real.volume_pi_le_diam_pow _
    _ ≤ ((L:ℝ≥0∞)*(2*ENNReal.ofReal r))^k := by
      rw [ediam_closure,Fintype.card_fin]
      apply pow_le_pow_left' _ k
      refine (ediam_image_le_iff.mpr fun x hx y hy =>
        (hf (ha hx) (ha hy)).trans (mul_le_mul_right (edist_le_ediam_of_mem hx hy) _)).trans ?_
      exact mul_le_mul_right diam _
    _ = _ := by rw [←mul_assoc,mul_comm (L:ℝ≥0∞) 2,mul_pow]

omit [MeasurableSpace X] in
/-- A summable ordinary box-cover budget gives, for Lebesgue almost
every fibre, a summable dyadic light-mass budget on a finite ball cover
of that fibre. Only the original source needs a box cover. -/
theorem ae_fibre_cover_budget {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) {d : ℝ}
    (C : ℕ → Finset X) (cov : ∀ n, s⊆⋃ x∈C n, ball x (dyadic (n+1)))
    (hs : (∑' n, ((C n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^(d+k)))≠∞) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), ∃ D : ℕ → Finset X,
      (∀ n, fibre s f y⊆⋃ x∈D n, ball x (dyadic (n+1))) ∧
      (∑' n, ((D n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^d))≠∞ := by
  classical
  let R (n : ℕ) := dyadic (n+1)
  have rp (n : ℕ) : 0<R n := by unfold R dyadic; positivity
  let A (n : ℕ) (x : X) := s∩ball x (R n)
  let V (n : ℕ) (x : X) := closure (f '' A n x)
  let w (n : ℕ) := ENNReal.ofReal (R n^d)
  let S (n : ℕ) (y : Fin k → ℝ) :=
    ∑ x ∈ C n, (V n x).indicator (fun _ => w n) y
  have hV n x : MeasurableSet (V n x) := isClosed_closure.measurableSet
  have hS (n : ℕ) : Measurable (S n) :=
    Finset.measurable_sum (C n) fun x _ => measurable_const.indicator (hV n x)
  have moment (n : ℕ) : (∫⁻ y, S n y) ≤
      (2*(L:ℝ≥0∞))^k * (((C n).card:ℝ≥0∞)*ENNReal.ofReal (R n^(d+k))) := by
    change (∫⁻ y, ∑ x ∈ C n, (V n x).indicator (fun _ => w n) y) ≤ _
    rw [lintegral_finset_sum _ (fun x _ => measurable_const.indicator (hV n x))]
    calc
      _ = ∑ x ∈ C n, w n*volume (V n x) := by
        exact Finset.sum_congr rfl fun x _ => lintegral_indicator_const (hV n x) _
      _ ≤ ∑ x ∈ C n, (2*(L:ℝ≥0∞))^k*ENNReal.ofReal (R n^(d+k)) := by
        apply Finset.sum_le_sum
        intro x _
        have hv := volume_of_cover_image hf (show A n x⊆s from inter_subset_left) x
          (show A n x⊆ball x (R n) from inter_subset_right)
        refine (mul_le_mul_right hv _).trans_eq ?_
        unfold w
        rw [mul_left_comm,←ENNReal.ofReal_pow (rp n).le,←ENNReal.ofReal_mul (rpow_nonneg (rp n).le _)]
        rw [←rpow_natCast,←rpow_add (rp n)]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
  have summed : (∫⁻ y, ∑' n, S n y)<∞ := by
    rw [lintegral_tsum (fun n => (hS n).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum moment) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.mpr hs)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hS) summed.ne] with y hy
  let D (n : ℕ) := (C n).filter (fun x => y∈V n x)
  have cv (n : ℕ) : fibre s f y⊆⋃ x∈D n, ball x (dyadic (n+1)) := by
    rintro z ⟨hz,hzy⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp (cov n hz)
    obtain ⟨hx,hm⟩ := mem_iUnion.mp hx
    have ey : f z=y := hzy
    have hy' : y∈V n x := subset_closure ⟨z,⟨hz,hm⟩,ey⟩
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hx,hy'⟩,hm⟩⟩
  have eq (n : ℕ) : ((D n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^d) = S n y := by
    change ((D n).card:ℝ≥0∞)*w n = _
    rw [←nsmul_eq_mul,←Finset.sum_const]
    unfold D S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : y∈V n x <;> simp [h]
  exact ⟨D,cv,lt_top_iff_ne_top.mp (by simpa only [eq] using hy)⟩

/-- If an observation law is absolutely continuous, the same typical
fibre estimate applies to its actual finite conditional measures. -/
theorem ae_fibre_upper_local_slope {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) {d : ℝ} (hd : 0≤d)
    (C : ℕ → Finset X) (cov : ∀ n, s⊆⋃ x∈C n, ball x (dyadic (n+1)))
    (hs : (∑' n, ((C n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^(d+k)))≠∞)
    (η : Measure (Fin k → ℝ)) (ac : η≪volume)
    (ν : (Fin k → ℝ) → Measure X) [∀ y, IsFiniteMeasure (ν y)]
    (carried : ∀ᵐ y ∂η, ∀ᵐ z ∂ν y, z∈fibre s f y) :
    ∀ᵐ y ∂η, ∀ᵐ z ∂ν y, ∀ b>d, ∀ᶠ r : ℝ in 𝓝[>] 0,
      FibreMeasure.localSlope (ν y) z r < b := by
  filter_upwards [ac.ae_le (ae_fibre_cover_budget hf C cov hs),carried] with y hy hc
  obtain ⟨D,hD,hfin⟩ := hy
  exact ae_upper_slope_from_dyadic_covers (ν y) hd (fibre s f y) hc D hD hfin

end ConditionalPowers.BoxFibreCounts

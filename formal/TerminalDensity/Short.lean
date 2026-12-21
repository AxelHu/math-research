import TerminalDensity.Fill

/-! A row need only have the prescribed density on short initial
intervals. If there is a long gap to the next deficient row, apply
the reverse shift at its far endpoint to the unused length. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

structure ShortRow (A G w : ℝ → ℝ) (b L ρ : ℝ) : Prop where
  input : Profile A
  output : Profile G
  shifts : Profile w
  length : 0 < L
  range : L ≤ b
  density : 0 < ρ
  total : ρ ≤ 1
  first : ∀ v ∈ Icc 0 L, ρ * v ≤ prim w v
  mix : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), Rule A G w b z.1 z.2

namespace ShortRow
variable {A G w : ℝ → ℝ} {b L ρ : ℝ} (r : ShortRow A G w b L ρ)
include r

theorem short : Row A G w L ρ := by
  refine ⟨r.input, r.output, r.shifts, r.length, r.density, r.total, r.first, ?_⟩
  filter_upwards [r.mix] with z hz
  exact fun ha ht => hz ⟨ha.1, ha.2.trans r.range⟩ ⟨ht.1, ht.2.trans r.range⟩

theorem long : Row A G w b (ρ * L / b) := by
  have hb := r.length.trans_le r.range
  have hp := mul_pos r.density r.length
  refine ⟨r.input, r.output, r.shifts, hb, div_pos hp hb, ?_, ?_, r.mix⟩
  · rw [div_le_iff₀ hb, one_mul]
    exact (mul_le_of_le_one_left r.length.le r.total).trans r.range
  intro v hv
  rcases le_total v L with h | h
  · apply le_trans _ (r.first v ⟨hv.1, h⟩)
    apply mul_le_mul_of_nonneg_right _ hv.1
    rw [div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_left r.range r.density.le
  · have hw : 0 ≤ prim w v - prim w L := by
      rw [r.shifts.diff]
      exact intervalIntegral.integral_nonneg h (fun z _ => r.shifts.nn z)
    have h1 := mul_le_mul_of_nonneg_left hv.2 (div_pos hp hb).le
    rw [div_mul_cancel₀ _ hb.ne'] at h1
    exact (h1.trans (r.first L ⟨r.length.le, le_rfl⟩)).trans (sub_nonneg.mp hw)

theorem front (h : ∀ v ∈ Ioc 0 L, 0 < prim A v) :
    ∃ u ∈ Icc 0 L, ρ * u ≤ prim G u - prim A u ∧ prim G L - prim G u = L - u := by
  obtain ⟨u, hu, hmax⟩ := (Row.out_compact (A := A) (G := G) (w := w) (b := L)).exists_isGreatest
    ⟨0, mem_insert _ _⟩
  have hu' := r.short.out_range hu
  refine ⟨u, hu', r.short.core h hu, ?_⟩
  exact r.short.no_output hu'.1 hu'.2 le_rfl (fun z hz hzo => hz.1.not_ge (hmax hzo))

theorem carry (h : ∀ v ∈ Ioc 0 L, 0 < prim A v) {t : ℝ}
    (ht : t ∈ outgoing A G w b) (hlt : L ≤ t) :
    ρ * L ≤ prim G t - prim A t := by
  obtain ⟨u, hu, hp, hg⟩ := r.front h
  obtain ⟨v, ⟨hv, hlv⟩, hmin⟩ :=
    (Row.out_compact.inter_right isClosed_Ici).exists_isLeast ⟨t, ht, mem_Ici.mpr hlt⟩
  change L ≤ v at hlv
  have hvt : v ≤ t := hmin ⟨ht, hlt⟩
  have hvb := (r.long.out_range hv).2
  have htb := (r.long.out_range ht).2
  have hg' := r.long.no_output r.length.le hlv hvb
    (fun z hz hzo => hz.2.not_ge (hmin ⟨hzo, hz.1.le⟩))
  have hr := r.long.reverse hv (r.length.trans_le hlv) hu.1 (hu.2.trans hlv) hvb
  rw [sub_self, prim_zero, sub_zero] at hr
  have hm : prim w (L - u) ≤ prim w (v - u) := by
    apply sub_nonneg.mp
    rw [r.shifts.diff]
    exact intervalIntegral.integral_nonneg (sub_le_sub hlv (le_refl u))
      (fun z _ => r.shifts.nn z)
  have hw := r.first (L - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hlast := diff_le r.input r.output hvt (r.long.dominates.mono
    fun _ hdom hzt => hdom ⟨(r.length.trans_le hlv).le.trans hzt.1.le, hzt.2.le.trans htb⟩)
  linarith

end ShortRow
end TerminalDensity

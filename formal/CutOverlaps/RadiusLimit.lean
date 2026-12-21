import CutOverlaps.RadiusScale

/-! A monotone positive-radius ball mass with a dyadic exponent
has the same exponent without any restriction on radii. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Ball
open Cells Phase

theorem all_radii {F : ℝ → ℝ} {D : ℝ} (mono : Monotone F)
    (live : ∀ n, 0 < F (period n)) (d : 0 ≤ D)
    (lim : Tendsto (fun n : ℕ => bits (F (period n)) / n) atTop (𝓝 D)) :
    Tendsto (fun r : ℝ => Real.log (F r) / Real.log r) (𝓝[>] 0) (𝓝 D) := by
  apply tendsto_order.mpr
  constructor
  · intro t low
    obtain ⟨u,tu,ud⟩ := exists_between low
    have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max t 0 / (u-t)))
    obtain ⟨N,ready⟩ := eventually_atTop.1
      (((lim.eventually (lt_mem_nhds ud)).and large).and (eventually_gt_atTop 0))
    filter_upwards [bracket N] with r hr
    obtain ⟨_,bp,n,late,lo,hi,left,right⟩ := hr
    obtain ⟨⟨price,room⟩,pos⟩ := ready n late
    have slope := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp price
    have good := (live (n+1)).trans_le (mono lo)
    have cmp := bit_order good (mono hi)
    rw [ratio_logs]
    apply (lt_div_iff₀ bp).mpr
    have paid := (div_le_iff₀ (sub_pos.mpr tu)).mp room
    rcases le_total t 0 with neg | nonneg
    · linarith only [paid,le_max_right t 0,cmp,slope,mul_le_mul_of_nonpos_left left neg]
    linarith only [paid,le_max_left t 0,cmp,slope,mul_le_mul_of_nonneg_left right nonneg]
  intro t high
  obtain ⟨u,du,ut⟩ := exists_between high
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (u / (t-u)))
  obtain ⟨N,ready⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds du)).and large)
  filter_upwards [bracket N] with r hr
  obtain ⟨_,bp,n,late,lo,_,left,_⟩ := hr
  have price := (ready (n+1) (by omega)).1
  have slope := (div_lt_iff₀ (by positivity : (0:ℝ) < (n+1:ℕ))).mp price
  rw [Nat.cast_succ] at slope
  have cmp := bit_order (live (n+1)) (mono lo)
  rw [ratio_logs]
  apply (div_lt_iff₀ bp).mpr
  linarith only [(div_le_iff₀ (sub_pos.mpr ut)).mp (ready n late).2,
    cmp,slope,mul_le_mul_of_nonneg_left left (d.trans high.le)]

end CutOverlaps.Ball

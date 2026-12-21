import CutOverlaps.TotalGain
import CutOverlaps.Limit

/-! The full exterior information is sublinear. Its uniform bound
depends only on the alphabet and the single stationary process. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps

theorem gainBound_limit (m : ℕ) (D η : ℝ) :
    Tendsto (fun n : ℕ => gainBound m n D η / (n:ℝ)) atTop (𝓝 (factor m * η)) := by
  have p : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have a : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have b := ((tendsto_const_nhds (x := Real.log D / Real.log 2)).mul a).add
    (tendsto_const_nhds (x := factor m * η))
  have z := b.add (((tendsto_const_nhds (x := 2 / Real.log 2)).mul p).mul a)
  simp only [mul_zero,zero_add,add_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold gainBound limitBits factor
  field_simp

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (p : Process A)

theorem out : Tendsto (fun n : ℕ => exteriorInfo p n / (n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    exact Eventually.of_forall fun n => ht.trans_le
      (div_nonneg (exteriorInfo_nonneg p n) (by positivity))
  · intro t ht
    have h : ContinuousAt (fun x => factor (Fintype.card A) * x) (0:ℝ) := by fun_prop
    have small := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have ev := small.eventually (gt_mem_nhds (show factor (Fintype.card A) * 0 < t by
      simpa using ht))
    obtain ⟨η,hη,low⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and ev).exists
    obtain ⟨D,_,b⟩ := exteriorInfo_bound p hη
    filter_upwards [(gainBound_limit (Fintype.card A) D η).eventually
      (gt_mem_nhds low)] with n hn
    exact (div_le_div_of_nonneg_right (b n) (by positivity : 0 ≤ (n:ℝ))).trans_lt hn

end CutOverlaps

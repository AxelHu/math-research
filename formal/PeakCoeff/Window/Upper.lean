import PeakCoeff.Window.ReverseCycle
import PeakCoeff.Window.ThresholdRange

/-! Summing a periodic correction. The upper bound applies to all
real initial angles and has a constant boundary error. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set Filter Topology

theorem principal_period {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (z : ℝ) :
    f (principal z)=f z := (hp.int_mul (winding z)).sub_eq z

namespace Branch
variable {s : ℕ} {δ : ℝ} {V : ℝ → ℝ} (h : Branch s δ V) (hs : 3≤s)
include h hs

theorem global_bound (z : ℝ) : candidate δ V z ≤ level s δ V z := by
  have he := (h.loss_exact hs (principal_mem z)).1
  rw [principal_period h.repeat_loss] at he
  exact sub_nonneg.mp he

theorem bound : ∃ C : ℝ,0≤C ∧ ∀ z : ℝ, |V z|≤C := by
  refine ⟨rate s*π+|V 0|,add_nonneg (mul_nonneg (rate_pos hs).le pi_pos.le) (abs_nonneg _),
    fun z => ?_⟩
  have hb := h.lip (principal z) 0
  rw [principal_period h.periodic,sub_zero] at hb
  have ht := hb.trans (mul_le_mul_of_nonneg_left (principal_mem z) (rate_pos hs).le)
  exact le_trans (by simpa only [sub_zero] using abs_sub_le (V z) (V 0) 0)
    (add_le_add_left ht |V 0|)

theorem adjusted (N : ℕ) (z : ℝ) (C : ℝ) (hc : ∀ x,|V x|≤C) :
    zSum s δ N z+2*V z ≤ N*(2*mean s δ)+2*C := by
  induction N generalizing z with
  | zero =>
    simp only [zSum,angularSum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc z)) (by norm_num)
  | succ n ih =>
    have he := h.global_bound hs z
    unfold candidate level at he
    rw [zSum_step hs]
    push_cast
    linarith only [he,ih ((s:ℝ)*z+π)]

theorem maximum : average s (-angle s+δ) = 2*mean s δ := by
  obtain ⟨C,_,hc⟩ := h.bound hs
  have hi (n : ℕ) : best s (-angle s+δ) n ≤ n*(2*mean s δ)+4*C := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have he := h.adjusted hs n (x-angle s) C hc
    rw [zSum,sub_add_cancel] at he
    linarith only [he,(abs_le.mp (hc (x-angle s))).1]
  refine le_antisymm ?_ (mean_lower hs δ)
  have ht : Tendsto (fun n : ℕ => 4*C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ht.const_add (2*mean s δ)
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto (average_limit _ _) hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0<(n:ℝ) := by positivity
  rw [div_le_iff₀' hp,mul_add,mul_div_cancel₀ _ hp.ne']
  exact hi n

end Branch

theorem at_threshold {s : ℕ} (hs : 3≤s) :
    average s (-angle s + threshold s) = 2*mean s (threshold s) := by
  obtain ⟨V,h⟩ := endpoint_branch hs
  exact h.maximum hs

end PeakWindow

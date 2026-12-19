import PeakCoeff.Window.OddFamily
import PeakCoeff.Window.ThresholdRange

/-! The total deficit of genuine odd cycles converges to the switching
difference. Consequently any shift strictly past the calculated
endpoint has a better periodic orbit. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology Finset

variable {s : ℕ} (hs : 3≤s)
include hs

theorem deficit_limit (δ : ℝ) :
    Tendsto (fun k : ℕ => deficit s δ k (amplitude s k)) atTop (𝓝 (balance s δ)) := by
  have he : balance s δ = -sin (contact s)*sin δ -
      ∑' n, summand s δ (-contact s) (-contact s) n := by
    rw [←switch_difference hs,switching_series,branchValue,sin_neg]
    ring
  have hi : Tendsto (fun k : ℕ => deficit s δ k (2*contact s)) atTop (𝓝 (balance s δ)) := by
    simp only [ideal_deficit,he]
    exact ((sum_exists hs δ (-contact s) (-contact s)).hasSum.tendsto_sum_nat.comp
      long_odd).const_sub _
  apply tendsto_of_tendsto_of_dist hi
  have hh : Tendsto (fun k : ℕ => rate s * |2*contact s-amplitude s k|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      (((amplitude_limit hs).const_sub (2*contact s)).abs.const_mul (rate s))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => dist_nonneg)
  intro k
  dsimp only
  rw [Real.dist_eq]
  exact deficit_lip hs _ _ _ _

theorem balance_zero : balance s (threshold s) = 0 := by
  rw [←switch_difference hs,threshold_match hs,sub_self]

theorem negative_balance {δ : ℝ} (hd : threshold s<δ) (hπ : δ≤π) : balance s δ<0 := by
  obtain ⟨h₁,h₂⟩ := angle_range hs
  have hc := cos_pos_of_mem_Ioo (x:=threshold s) (by constructor <;> linarith [pi_pos])
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hd) (by linarith)
  have he : cos (threshold s)*balance s δ = -B s*sin (δ-threshold s) := by
    have hz := balance_zero hs
    unfold balance at hz ⊢
    rw [sin_sub]
    linear_combination cos δ * hz
  apply neg_of_mul_neg_right _ hc.le
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (B_pos hs)) hp

theorem beyond {δ : ℝ} (hd : threshold s<δ) (hπ : δ≤π) :
    2*mean s δ < average s (-angle s+δ) := by
  obtain ⟨k,hk⟩ := ((deficit_limit hs δ).eventually_lt_const (negative_balance hs hd hπ)).exists
  have hp : 0<oddLength k := by unfold oddLength; omega
  apply lt_of_lt_of_le _ ((odd_cycle hs k).average_bound hs δ hp)
  rw [lt_div_iff₀ (by positivity : 0<(oddLength k:ℝ))]
  unfold deficit at hk
  linarith only [hk]

end PeakWindow

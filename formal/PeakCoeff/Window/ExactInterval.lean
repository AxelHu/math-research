import PeakCoeff.Window.Reflection
import PeakCoeff.Window.Escape

/-! The exact two-cycle half-width for every integer base at least
three. This uses real suprema over the entire initial angle space. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set Filter Topology

variable {s : ℕ} (hs : 3≤s)
include hs

theorem inside {δ : ℝ} (hδ : |δ|≤threshold s) :
    average s (-angle s+δ) = 2*mean s δ := by
  obtain ⟨hp,hu⟩ := angle_range hs
  obtain ⟨l,r,hl,hr,_,he,hm⟩ := phase_mix hp hu hδ
  have h (n : ℕ) : best s (-angle s+δ) n ≤ (l+r)*best s (-angle s+threshold s) n := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h₀ := mix_path hs hm n (x-angle s)
    rw [zSum,sub_add_cancel] at h₀
    rw [h₀,add_mul]
    have h₁ := zSum_le s (-threshold s) n (x-angle s)
    rw [best_reflect hs] at h₁
    exact add_le_add (mul_le_mul_of_nonneg_left (zSum_le _ _ _ _) hl)
      (mul_le_mul_of_nonneg_left h₁ hr)
  have ht := (average_limit s (-angle s+threshold s)).const_mul (l+r)
  rw [at_threshold hs] at ht
  have hf : (l+r)*(2*mean s (threshold s))=2*mean s δ := by
    rw [cos_neg] at he
    unfold mean
    rw [he]
    ring
  rw [hf] at ht
  apply le_antisymm _ (mean_lower hs δ)
  apply le_of_tendsto_of_tendsto (average_limit _ _) ht
  filter_upwards with n
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem outside {δ : ℝ} (hδ : threshold s< |δ|) (hp : |δ|≤π) :
    2*mean s δ < average s (-angle s+δ) := by
  have he := beyond hs hδ hp
  rcases le_total 0 δ with h|h
  · rwa [abs_of_nonneg h] at he
  · rw [abs_of_nonpos h,average_reflect hs,mean,cos_neg] at he
    exact he

theorem exact_interval (δ : ℝ) (hp : |δ|≤π) :
    (average s (-π/((s:ℝ)-1)+δ)=2*cos (π/((s:ℝ)+1))*cos δ ↔ |δ|≤threshold s) ∧
    (threshold s< |δ| →
      2*cos (π/((s:ℝ)+1))*cos δ < average s (-π/((s:ℝ)-1)+δ)) := by
  rw [neg_div,←angle,←contact,mul_assoc]
  have hout := fun (h : threshold s< |δ|) => outside hs h hp
  exact ⟨⟨fun he => le_of_not_gt (fun h => (hout h).ne he.symm),inside hs⟩,hout⟩

theorem two_cycle_limit (δ : ℝ) (hp : |δ|≤π) :
    Tendsto (fun N : ℕ => best s (-π/((s:ℝ)-1)+δ) N/N) atTop
      (𝓝 (2*cos (π/((s:ℝ)+1))*cos δ)) ↔ |δ|≤threshold s := by
  rw [←(exact_interval hs δ hp).1]
  exact ⟨fun h => tendsto_nhds_unique (average_limit _ _) h,
    fun h => h ▸ average_limit _ _⟩

end PeakWindow

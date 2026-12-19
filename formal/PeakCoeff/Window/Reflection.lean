import PeakCoeff.Window.Upper

/-! Reflection in angular coordinates and changes of phase by positive
linear combinations of two endpoint observables. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set Filter Topology

theorem phase_mix {d : ℝ} (hd : 0<d) (hd' : d<π/4) {δ : ℝ} (hδ : |δ|≤d) :
    ∃ l r : ℝ,0≤l ∧ 0≤r ∧ 0<l+r ∧ cos δ=l*cos d+r*cos (-d) ∧
      ∀ z, observable δ z=l*observable d z+r*observable (-d) z := by
  have hp := sin_pos_of_pos_of_lt_pi hd (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show d ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
  have hs := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hp) hc
  obtain ⟨h₁,h₂⟩ := abs_le.mp hδ
  let l := sin (d+δ)/(2*sin d*cos d)
  let r := sin (d-δ)/(2*sin d*cos d)
  have hl : 0≤l := div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos])) hs.le
  have hr : 0≤r := div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos])) hs.le
  have hl' : l*(2*sin d*cos d)=sin d*cos δ+cos d*sin δ := by
    rw [←sin_add]
    exact div_mul_cancel₀ _ hs.ne'
  have hr' : r*(2*sin d*cos d)=sin d*cos δ-cos d*sin δ := by
    rw [←sin_sub]
    exact div_mul_cancel₀ _ hs.ne'
  have he : cos δ=l*cos d+r*cos (-d) := by
    rw [cos_neg]
    apply (mul_left_inj' hp.ne').mp
    linarith only [hl',hr']
  have he' : sin δ=l*sin d+r*sin (-d) := by
    rw [sin_neg]
    apply (mul_left_inj' hc.ne').mp
    linarith only [hl',hr']
  have hpos : 0<l+r := by
    have hu := cos_pos_of_mem_Ioo (show δ ∈ Ioo (-(π/2)) (π/2) by
      constructor <;> linarith [pi_pos])
    rw [he,cos_neg,←add_mul] at hu
    exact pos_of_mul_pos_left hu hc.le
  refine ⟨l,r,hl,hr,hpos,he,fun z => ?_⟩
  unfold observable
  rw [cos_add,cos_add,cos_add,he,he']
  ring

variable {s : ℕ} (hs : 3≤s)
include hs

theorem reflect_path (δ : ℝ) (N : ℕ) (z : ℝ) :
    zSum s (-δ) N (-z)=zSum s δ N z := by
  induction N generalizing z with
  | zero => simp [zSum,angularSum]
  | succ n ih =>
    rw [zSum_step hs,zSum_step hs,show (s:ℝ)* -z + π = -(s*z+π)+2*π by ring,
      zSum_periodic _ _ _,ih,observable,observable,←neg_add,cos_neg]

theorem best_reflect (δ : ℝ) (N : ℕ) :
    best s (-angle s+ -δ) N=best s (-angle s+δ) N := by
  have h (d : ℝ) : best s (-angle s+ -d) N ≤ best s (-angle s+d) N := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have he := (reflect_path hs d N (angle s-x)).le.trans (zSum_le _ _ _ _)
    rw [zSum,show -(angle s-x)+angle s=x by ring] at he
    exact he
  exact le_antisymm (h δ) (by simpa using h (-δ))

theorem average_reflect (δ : ℝ) :
    average s (-angle s+ -δ)=average s (-angle s+δ) := by
  apply tendsto_nhds_unique (average_limit _ _)
  simp only [best_reflect hs]
  exact average_limit _ _

theorem mix_path {d δ l r : ℝ}
    (he : ∀ z, observable δ z=l*observable d z+r*observable (-d) z) (N : ℕ) (z : ℝ) :
    zSum s δ N z=l*zSum s d N z+r*zSum s (-d) N z := by
  induction N generalizing z with
  | zero => simp [zSum,angularSum]
  | succ n ih =>
    rw [zSum_step hs,zSum_step hs,zSum_step hs,ih,he]
    ring

end PeakWindow

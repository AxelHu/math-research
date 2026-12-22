import EntropySubgroups.Window.Compact

/-!
# Truncating a window without losing the terminal mass

Cut both ends of a finite segment by continuous ramps. Shrinking
the values as well as the segment permits an upper endpoint of one.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

variable {a b h ε : ℝ} {f g : Curve}

private def ramp (a b ε x : ℝ) :=
  max 0 (min 1 (min ((x - a) / ε) ((b - x) / ε)))

private def cut (a b ε : ℝ) (f : Curve) : Curve :=
  ⟨fun x => (1 - ε) * ramp a b ε x * f x, by
    unfold ramp
    fun_prop⟩

private theorem cut_le (hε : 0 < ε) (he : ε ≤ 1) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    (a b t : ℝ) : cut a b ε f t ∈ Set.Ico (0:ℝ) 1 ∧ cut a b ε f t ≤ f t := by
  have hr : ramp a b ε t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hn := sub_nonneg.mpr he
  have hlow := mul_nonneg hn hr.1
  have hu := mul_le_of_le_one_right hn hr.2
  have hm := hu.trans_lt (sub_lt_self 1 hε)
  exact ⟨⟨mul_nonneg hlow (hf _).1,
    (mul_le_of_le_one_right hlow (hf _).2).trans_lt hm⟩,
    mul_le_of_le_one_left (hf t).1 hm.le⟩

private theorem inner_bound (hε : 0 < ε) (he : ε ≤ 1) (hab : a + ε ≤ b - ε)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    (1 - ε) * area (a + ε) (b - ε) f ≤ area a b (cut a b ε f) := by
  calc
    _ = area (a + ε) (b - ε) ((1 - ε) • f) := by rw [map_smul, smul_eq_mul]
    _ ≤ area (a + ε) (b - ε) (cut a b ε f) := by
      apply area_mono hab
      intro t ht
      have h₁ : 1 ≤ (t - a) / ε := (le_div_iff₀ hε).mpr (by linarith only [ht.1])
      have h₂ : 1 ≤ (b - t) / ε := (le_div_iff₀ hε).mpr (by linarith only [ht.2])
      have hr : ramp a b ε t = 1 := by
        rw [ramp, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]
      change (1 - ε) * f t ≤ (1 - ε) * ramp a b ε t * f t
      rw [hr, mul_one]
    _ ≤ _ := area_nested (fun t => (cut_le hε he hf a b t).1.1)
      (by linarith only [hε]) (by linarith only [hε])

private theorem ramp_comparison (hh : 0 ≤ h) (hε : 0 < ε) (he : ε ≤ 1)
    (hab : a + ε ≤ b - ε) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers h f g) :
    let m := (1 - ε) * area (a + ε) (b - ε) f
    m + h * (1 - exp (-m)) ≤ area (a - h) b g := by
  have hc' : Covers h (cut a b ε f) g := by
    intro t u hu
    have hv := cut_le hε he hf a b (t + u)
    exact (lift_mono _ ⟨hv.1.1, hv.1.2.le⟩ (hf _) hv.2).trans (hc t u hu)
  have hl (t : ℝ) (ht : t ≤ a) : cut a b ε f t = 0 := by
    have hz : ramp a b ε t = 0 :=
      max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le)))
    simp [cut, hz]
  have hr (t : ℝ) (ht : b ≤ t) : cut a b ε f t = 0 := by
    have hz : ramp a b ε t = 0 :=
      max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le)))
    simp [cut, hz]
  have hm := inner_bound hε he hab hf
  apply le_trans _ (compact_bound hh (by linarith only [hab, hε])
    (fun t => (cut_le hε he hf a b t).1) hl hr hc')
  exact add_le_add hm (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hm)) 1) hh)

theorem area_self (f : Curve) (a : ℝ) : area a a f = 0 := by
  linarith only [area_split f a a a]

/-- The cost of the cut at the left endpoint is confined to one window
width to its left. No tail decay or integrability assumptions are needed. -/
theorem tail_bound (hh : 0 ≤ h) (hab : a ≤ b)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hc : Covers h f g) :
    area a b f + h * (1 - exp (-area a b f)) ≤ area (a - h) b g := by
  rcases hab.eq_or_lt with he | hp
  · subst b
    rw [area_self, neg_zero, Real.exp_zero, sub_self, mul_zero, add_zero]
    exact area_nonneg (sub_le_self _ hh) (fun t => (hf t).1.trans (hc.dominates hh t))
  let m (e : ℝ) := (1 - e) * area (a + e) (b - e) f
  have hm : Continuous m := by
    have he (e : ℝ) : area (a + e) (b - e) f =
        accumulate f 0 (b - e) - accumulate f 0 (a + e) := (area_sub _ _ _ _).symm
    unfold m
    simp_rw [he]
    fun_prop
  have hcont : Continuous (fun e => m e + h * (1 - exp (-m e))) := by fun_prop
  have ht : Tendsto (fun e => m e + h * (1 - exp (-m e))) (𝓝[>] 0)
      (𝓝 (area a b f + h * (1 - exp (-area a b f)))) := by
    simpa only [m, sub_zero, add_zero, one_mul] using
      (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (show 0 < (b - a) / 2 by linarith only [hp])] with e he he'
  exact ramp_comparison hh he.1 he.2 (by linarith only [he'.2]) hf hc

end EntropySubgroups.Window

import ContactProfiles.Comparison
import Mathlib.Topology.Order.LiminfLimsup

/-! Sharp constants in the extended nonnegative reals, including the
zero and infinite limsups. -/

noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace ContactProfiles

def powerLimsup (f : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  limsup (fun t => ENNReal.ofReal (f t / t ^ p)) (𝓝[>] (0 : ℝ))

theorem bound_of_limsup_lt {f g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ t > 0, 0 < g t)
    (h : limsup (fun t => ENNReal.ofReal (f t / g t)) (𝓝[>] (0 : ℝ)) <
      ENNReal.ofReal C) :
    ∃ b > 0, ∀ t, 0 < t → t ≤ b → f t ≤ C * g t := by
  have hlt := eventually_lt_of_limsup_lt h
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hlt
  refine ⟨b, hb, ?_⟩
  intro t ht htb
  have hh : ENNReal.ofReal (f t / g t) < ENNReal.ofReal C := hsub ⟨ht, htb⟩
  exact ((div_lt_iff₀ (hg t ht)).mp ((ENNReal.ofReal_lt_ofReal_iff hC).mp hh)).le

theorem limsup_le_of_bound {f g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t > 0, 0 < g t)
    (h : ∃ b > 0, ∀ t, 0 < t → t ≤ b → f t ≤ C * g t) :
    limsup (fun t => ENNReal.ofReal (f t / g t)) (𝓝[>] (0 : ℝ)) ≤
      ENNReal.ofReal C := by
  obtain ⟨b, hb, hb'⟩ := h
  refine limsup_le_of_le ?_ ?_
  · isBoundedDefault
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hg t ht.1)).mpr (hb' t ht.1 ht.2))

theorem powerLimsup_root {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {q : ℝ} (hq : 0 < q) :
    powerLimsup f q⁻¹ ^ q =
      limsup (fun t => ENNReal.ofReal (f t ^ q / t)) (𝓝[>] (0 : ℝ)) := by
  have hm : Monotone (fun x : ℝ≥0∞ => x ^ q) :=
    fun _ _ h => ENNReal.rpow_le_rpow h hq.le
  unfold powerLimsup
  rw [hm.map_limsup_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt]
  apply limsup_congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  change ENNReal.ofReal (f t / t ^ q⁻¹) ^ q = _
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hf t) (Real.rpow_nonneg ht0.le _)) hq.le,
    Real.div_rpow (hf t) (Real.rpow_nonneg ht0.le _), Real.rpow_inv_rpow ht0.le hq.ne']

namespace Section.Anchor

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Section X E} (a : S.Anchor)

theorem limsup_upper [ProperSpace E] {γ : ℝ} (hγ : γ < 1) :
    powerLimsup S.omega (1 - γ)⁻¹ ^ (1 - γ) ≤ powerLimsup a.H γ := by
  rw [powerLimsup_root S.omega_nonneg (sub_pos.mpr hγ)]
  by_contra! hbad
  obtain ⟨C, hC, hAC, hCU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbad
  obtain ⟨B, _, hCB, hBU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hCU
  have hCp : 0 < C := ENNReal.ofReal_pos.mp (bot_le.trans_lt hAC)
  have hBp : 0 < B := ENNReal.ofReal_pos.mp (bot_le.trans_lt hCB)
  have hR : a.RadiusBound γ C := bound_of_limsup_lt
    (f := a.H) (g := fun t => t ^ γ) hCp (fun _ ht => Real.rpow_pos_of_pos ht _) hAC
  have hΩ := a.upper hγ hC ((ENNReal.ofReal_lt_ofReal_iff hBp).mp hCB) hR
  exact hBU.not_ge (limsup_le_of_bound (f := fun t => S.omega t ^ (1 - γ))
    (g := id) (fun _ ht => ht) hΩ)

theorem limsup_lower {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ENNReal.ofReal γ * powerLimsup a.H γ ≤ powerLimsup S.omega (1 - γ)⁻¹ ^ (1 - γ) := by
  rw [powerLimsup_root S.omega_nonneg (sub_pos.mpr hγ')]
  by_contra! hbad
  obtain ⟨B, hB, hUB, hBA⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbad
  obtain ⟨C, _, hdiv, hCA⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.div_lt_of_lt_mul' hBA)
  have hBp : 0 < B := ENNReal.ofReal_pos.mp (bot_le.trans_lt hUB)
  have hCp : 0 < C := ENNReal.ofReal_pos.mp (bot_le.trans_lt hdiv)
  have hBC : B < C * γ := by
    have hdiv' := (ENNReal.div_lt_iff
      (Or.inl (ENNReal.ofReal_pos.mpr hγ).ne') (Or.inl ENNReal.ofReal_ne_top)).mp hdiv
    rw [← ENNReal.ofReal_mul hCp.le] at hdiv'
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hCp hγ)).mp hdiv'
  have hΩ : S.HeightBound γ B := bound_of_limsup_lt
    (f := fun t => S.omega t ^ (1 - γ)) (g := id) hBp (fun _ ht => ht) hUB
  have hR := a.lower hγ hγ' hCp hB hBC hΩ
  exact hCA.not_ge (limsup_le_of_bound (f := a.H) (g := fun t => t ^ γ)
    (fun _ ht => Real.rpow_pos_of_pos ht _) hR)

/-- The two inequalities of Theorem 3.1 in their original normalization. -/
theorem sharp_comparison [ProperSpace E] {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    (ENNReal.ofReal γ * powerLimsup a.H γ) ^ (1 - γ)⁻¹ ≤ powerLimsup S.omega (1 - γ)⁻¹ ∧
    powerLimsup S.omega (1 - γ)⁻¹ ≤ (powerLimsup a.H γ) ^ (1 - γ)⁻¹ := by
  have hq := sub_pos.mpr hγ'
  have lo := ENNReal.rpow_le_rpow (a.limsup_lower hγ hγ') (inv_pos.mpr hq).le
  have hi := ENNReal.rpow_le_rpow (a.limsup_upper hγ') (inv_pos.mpr hq).le
  rw [ENNReal.rpow_rpow_inv hq.ne'] at lo hi
  exact ⟨lo, hi⟩

end Section.Anchor
end ContactProfiles

import ContactProfiles.Section
import Mathlib.Analysis.Asymptotics.Defs

/-! Uniform localization at the zero set. No unique zero is needed here. -/

noncomputable section
open Set Filter Topology Asymptotics

namespace ContactProfiles.Section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : Section X E)

theorem contact_estimate {x z : X} {p : E} (hc : S.Contact x p) :
    S.F x + S.A z p ≤ ‖S.A z - S.A x‖ * ‖p‖ := by
  calc
    _ = (S.A z - S.A x) p := by
      rw [ContinuousLinearMap.sub_apply]
      linarith [hc.2]
    _ ≤ ‖(S.A z - S.A x) p‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := (S.A z - S.A x).le_opNorm p

variable [CompactSpace X]

/-- A closed set missing every zero stays away from a whole sublevel set. -/
theorem sublevel_gap {Q : Set X} (hQ : IsClosed Q)
    (hmiss : ∀ z, S.F z = 0 → z ∉ Q) :
    ∃ b > 0, ∀ x, S.F x ≤ b → x ∉ Q := by
  by_cases h : Q.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hQ.isCompact.exists_isMinOn h S.continuous_F.continuousOn
    have hz' : 0 < S.F z :=
      lt_of_le_of_ne (S.nonneg z) fun h0 => hmiss z h0.symm hz
    refine ⟨S.F z / 2, half_pos hz', ?_⟩
    intro x hx hxQ
    exact (half_lt_self hz').not_ge ((hmin hxQ).trans hx)
  · exact ⟨1, zero_lt_one, fun x _ hx => h ⟨x, hx⟩⟩

/-- In operator norm every sufficiently low point is close to a zero. -/
theorem near_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, ∀ x, S.F x ≤ b → ∃ z, S.F z = 0 ∧ ‖S.A z - S.A x‖ < δ := by
  let Q := ⋂ z : X, ⋂ (_ : S.F z = 0), {x | δ ≤ ‖S.A z - S.A x‖}
  have hQ : IsClosed Q := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.sub S.continuous_A).norm
  have hm (z : X) (hz : S.F z = 0) : z ∉ Q := by
    intro h
    have hv : δ ≤ ‖S.A z - S.A z‖ := mem_iInter.mp (mem_iInter.mp h z) hz
    rw [sub_self, norm_zero] at hv
    exact hδ.not_ge hv
  obtain ⟨b, hb, h⟩ := S.sublevel_gap hQ hm
  refine ⟨b, hb, ?_⟩
  intro x hx
  by_contra! hn
  exact h x hx (mem_iInter.mpr fun z => mem_iInter.mpr fun hz => hn z hz)

theorem small_contacts {b : ℝ} (hb : 0 < b) :
    ∃ a > 0, ∀ x p, ‖p‖ ≤ a → S.Contact x p → S.F x ≤ b := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image S.continuous_A.norm.continuousOn
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b / max 1 M, div_pos hb hm, ?_⟩
  intro x p hp hc
  have hnorm : ‖S.A x‖ ≤ max 1 M :=
    (hM ⟨x, mem_univ _, rfl⟩).trans (le_max_right _ _)
  calc
    _ = -(S.A x p) := by linarith [hc.2]
    _ ≤ ‖S.A x p‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
    _ ≤ ‖S.A x‖ * ‖p‖ := (S.A x).le_opNorm p
    _ ≤ max 1 M * ‖p‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg p)
    _ ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hp

/-- The small-o conclusion in Theorem 3.1, also for multiple or no zeros. -/
theorem omega_littleO : S.omega =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := by
  apply isLittleO_iff.mpr
  intro δ hδ
  obtain ⟨b, hb, hnear⟩ := S.near_zero hδ
  obtain ⟨a, ha, hsmall⟩ := S.small_contacts hb
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  rw [Real.norm_of_nonneg (S.omega_nonneg t), Real.norm_of_nonneg ht.1.le]
  apply S.omega_le (mul_nonneg hδ.le ht.1.le)
  intro x p hp hc
  obtain ⟨z, hz, hdist⟩ := hnear x (hsmall x p (hp.trans ht.2) hc)
  have h0 := hc.1 z
  rw [hz, zero_add] at h0
  exact (le_add_of_nonneg_right h0).trans ((S.contact_estimate (z := z) hc).trans
    (mul_le_mul hdist.le hp (norm_nonneg _) hδ.le))

end ContactProfiles.Section

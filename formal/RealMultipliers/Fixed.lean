import RealMultipliers.Decay

/-! Existence, uniqueness and strict attraction from relative compactness. -/
noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers

variable {Ω : Set ℂ} {f : ℂ → ℂ} {p : ℂ}

namespace Embeds

theorem dilation (F : Embeds Ω f) (D : Domain Ω) :
    ∃ r : ℝ, 1 < r ∧ Dilatable Ω r 1 f := by
  obtain ⟨ε, hε, hd⟩ := dilation_margin D (F.compact D) F.inner
  exact ⟨1 + ε, lt_add_of_pos_right _ hε,
    dilatable_one F (fun z hz => subset_closure (mem_image_of_mem f hz)) hd⟩

theorem fixed_exists (F : Embeds Ω f) (D : Domain Ω) : ∃ p ∈ Ω, f p = p := by
  obtain ⟨x, hx⟩ := D.conn.nonempty
  obtain ⟨r, hr, hd⟩ := F.dilation D
  obtain ⟨C, hC⟩ := PairBound.exists_pair D hr hx (F.maps hx)
  have hcy : CauchySeq (fun n : ℕ => f^[n] x) := by
    apply cauchySeq_of_le_geometric (r⁻¹) C (inv_lt_one_of_one_lt₀ hr)
    intro n
    exact hC n f^[n] ((F.hol.differentiableOn.iterate F.maps n).analyticOnNhd D.op)
      (hd.iterate F D n)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcy
  have hp' := (tendsto_add_atTop_iff_nat 1).mpr hp
  have hΩ : p ∈ Ω := by
    apply F.inner
    apply isClosed_closure.mem_of_tendsto hp'
    apply Eventually.of_forall
    intro n
    rw [iterate_succ_apply']
    exact subset_closure (mem_image_of_mem f (F.maps.iterate n hx))
  refine ⟨p, hΩ, tendsto_nhds_unique ((F.hol _ hΩ).continuousAt.tendsto.comp hp) ?_⟩
  exact hp'.congr (fun n => iterate_succ_apply' f n x)

theorem small (F : Embeds Ω f) (D : Domain Ω) (hp : p ∈ Ω) (hf : f p = p) :
    ‖deriv f p‖ < 1 := by
  obtain ⟨r, hr, hd⟩ := F.dilation D
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp D.bounded
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (D.op.mem_nhds hp)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have ht : Tendsto (fun n : ℕ => (M + M) / δ * (r⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hr0).le
      (inv_lt_one_of_one_lt₀ hr)).const_mul ((M + M) / δ)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const zero_lt_one).exists
  have he : ‖deriv f^[n] p‖ < 1 := ((hd.iterate F D n).estimate hr hM hδ hball).trans_lt hn
  have hi : ∀ j : ℕ, HasDerivAt f^[j] ((deriv f p) ^ j) p := by
    intro j
    induction j with
    | zero => simpa using hasDerivAt_id p
    | succ j ih =>
      rw [pow_succ]
      exact ih.comp_of_eq p (F.hol _ hp).differentiableAt.hasDerivAt hf.symm
  rw [(hi n).deriv, norm_pow] at he
  exact lt_of_not_ge (fun h => he.not_ge (one_le_pow₀ h))

theorem attracting (F : Embeds Ω f) (D : Domain Ω) (hp : p ∈ Ω) (hf : f p = p) :
    Attracting Ω f p :=
  ⟨D.op, D.conn.isPreconnected, D.bounded, F.maps, F.hol, F.inj,
    fun _ hz => no_critical D.op F.hol F.inj hz, hp, hf, F.small D hp hf⟩

theorem unique_fixed (F : Embeds Ω f) (D : Domain Ω) :
    ∃! p : ℂ, p ∈ Ω ∧ f p = p := by
  obtain ⟨p, hp, hf⟩ := F.fixed_exists D
  refine ⟨p, ⟨hp, hf⟩, ?_⟩
  rintro z ⟨hz, he⟩
  have ht := (F.attracting D hp hf).converges hz
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
    ((show IsFixedPt f z from he).iterate n).symm) ht

theorem bounded_chart (F : Embeds Ω f) (D : Domain Ω) (hp : p ∈ Ω) (hf : f p = p) :
    Bornology.IsBounded (koenigs f p '' Ω) := by
  have A := F.attracting D hp hf
  have hK := ((F.compact D).image_of_continuousOn
    (A.analytic.continuousOn.mono F.inner)).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C / ‖deriv f p‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hC _ (mem_image_of_mem _ (subset_closure (mem_image_of_mem f hz)))
  rw [A.intertwines hz, norm_mul] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr A.ne)).mpr (by rwa [mul_comm])

end Embeds
end RealMultipliers

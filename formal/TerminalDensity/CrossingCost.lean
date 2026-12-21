import TerminalDensity.Covered

/-! The cost is compared on the closed set of reflection centres.
No lower bound on the length of components is needed. -/

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def cost (u : ℝ) : ℝ :=
  s.p * u - s.spent (2*u) - (2*(s.k : ℝ)-s.p) * prim s.m u -
    (2*s.q-s.p) * (prim s.covered u - prim s.m u) - 2*prim s.extra u

theorem Gap.cost_step {s : Ranks} {l r : ℝ} (g : s.Gap l r) : s.cost l ≤ s.cost r := by
  have ht := g.bridge
  rw [← g.coverage] at ht
  unfold cost
  rw [g.m_flat, g.extra_flat]
  linarith

theorem backward_cost : Backward s.cost s.centres s.centres := by
  intro t ht ht0
  by_cases h : ∀ z < t, ∃ u ∈ s.centres, z < u ∧ u < t
  · exact Or.inl ⟨ht, h⟩
  right
  push Not at h
  obtain ⟨z, hzt, hz⟩ := h
  have h0 : 0 ∈ s.centres := Or.inl rfl
  have hz0 := le_of_not_gt fun hn => ht0.not_ge (hz 0 h0 hn)
  obtain ⟨l, ⟨hl, hlz⟩, hmax⟩ := (s.compact_centres.inter_right isClosed_Iic).exists_isGreatest
    ⟨0, h0, mem_Iic.mpr hz0⟩
  have hlt : l < t := lt_of_le_of_lt hlz hzt
  have hl0 := (s.in_centres hl).1
  have htb := (s.in_centres ht).2
  refine ⟨l, hl, hlt, Gap.cost_step ⟨hl0, hlt, htb,
    hl.imp_right (fun hx => hx.1), (ht.resolve_left ht0.ne').1, ?_⟩⟩
  intro x hx hx'
  have hc : x ∈ s.centres := Or.inr ⟨hx', hl0.trans hx.1.le, hx.2.le.trans htb⟩
  rcases le_or_gt x z with h | h
  · exact hx.1.not_ge (hmax ⟨hc, h⟩)
  · exact hx.2.not_ge (hz x hc h)

theorem lip_mul (r : ℝ) : LipschitzWith ‖r‖₊ (fun u : ℝ => r*u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]

theorem cost_lipschitz : ∃ K, LipschitzWith K s.cost := by
  have hs := (cum_lip s.spatial s.p).add (cum_lip s.R_profile s.p)
  have hm := (lip_mul (2*(s.k : ℝ)-s.p)).comp s.activity.lip
  have hc := (lip_mul (2*s.q-s.p)).comp (s.covered_profile.lip.sub s.activity.lip)
  have he := (lip_mul 2).comp s.extra_profile.lip
  exact ⟨_, ((((lip_mul s.p).sub (hs.comp (lip_mul 2))).sub hm).sub hc).sub he⟩

theorem cost_slope : ∀ᵐ u : ℝ, u ∈ s.centres → ∃ d, HasDerivAt s.cost d u ∧ 0 ≤ d := by
  have h2 : 0 ≤ 2*s.b := by linarith [s.pos]
  have hz : (2 : ℝ) ≠ 0 := by norm_num
  filter_upwards [not_ae_point 0, not_ae_point s.b, s.doubled, s.activity.deriv s.pos.le,
    s.covered_profile.deriv s.pos.le, s.extra_profile.deriv s.pos.le,
    scale_ae (cum_deriv s.spatial s.p h2) hz,
    scale_ae (cum_deriv s.R_profile s.p h2) hz] with u hu0 hub hu hd hcov he hx hr
  intro hc
  have huc := s.in_centres hc
  have hto : u ∈ Ioo 0 s.b := ⟨huc.1.lt_of_ne hu0.symm, huc.2.lt_of_ne hub⟩
  have htw : 2*u ∈ Icc 0 (2*s.b) := ⟨by linarith [huc.1], by linarith [huc.2]⟩
  have hsum := ((hx htw).add (hr htw)).comp u ((hasDerivAt_id' u).const_mul 2)
  have ht := (((((hasDerivAt_id' u).const_mul (s.p : ℝ)).sub hsum).sub
    ((hd huc).const_mul (2*(s.k : ℝ)-s.p))).sub
    (((hcov huc).sub (hd huc)).const_mul (2*s.q-s.p))).sub ((he huc).const_mul 2)
  refine ⟨_, ht, ?_⟩
  rw [s.centre_full hc]
  linarith only [hu hto (hc.resolve_left hu0).1]

theorem cost_nonneg : 0 ≤ s.cost s.b := by
  obtain ⟨_, h⟩ := s.cost_lipschitz
  have he := crossing h s.compact_centres (fun _ hx => (s.in_centres hx).1)
    s.backward_cost (s.cost_slope.mono fun _ hd hc _ => hd hc) s.last
  have h0 : s.cost 0 = 0 := by simp [cost, spent]
  exact h0 ▸ he

end TerminalDensity.Ranks

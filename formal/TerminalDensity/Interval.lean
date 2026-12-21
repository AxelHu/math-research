import TerminalDensity.First

/-! Equality of the compact covering cost and the mass forces the
activity to be the indicator of one terminal interval. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity
namespace Profile

theorem before {f : ℝ → ℝ} (hf : Profile f) {b x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ start f b) : prim f x = 0 := by
  have he : ∀ᵐ y : ℝ, y ∈ Ioo 0 x → f y = 0 := by
    filter_upwards [hf.start_bound b] with y hy
    intro he
    exact le_antisymm (le_of_not_gt fun hp =>
      (he.2.trans_le h).not_ge (hy he.1 hp)) (hf.nn y)
  simpa using flat hf hx he

theorem after_silence {f : ℝ → ℝ} (hf : Profile f) {r : ℝ}
    (h : ∀ᵐ y : ℝ, y ∈ Ioo 0 r → f y = 0) {b : ℝ} (hb : r ≤ b) :
    r ≤ start f b := by
  have he : used f ⊆ Ici r := by
    apply hf.used_of_ae isClosed_Ici
    filter_upwards [h] with y hy
    intro hp hp'
    exact le_of_not_gt fun ht => hp'.ne' (hy ⟨hp, ht⟩)
  rcases (start_min f b).1 with h₁ | h₁
  · exact hb.trans_eq (Eq.symm h₁)
  · exact he h₁.1

theorem delta_le {f : ℝ → ℝ} (hf : Profile f) {u v : ℝ} (huv : u ≤ v) :
    prim f v - prim f u ≤ v-u := by
  have h := hf.om_diff u v
  linarith only [hf.om.rise huv, h]

theorem cap {f : ℝ → ℝ} (hf : Profile f) {v : ℝ} (hv : 0 ≤ v) : prim f v ≤ v := by
  simpa using hf.delta_le hv

end Profile
namespace Ranks
variable (s : Ranks)

def edge : ℝ := start s.m s.b

theorem edge_nn : 0 ≤ s.edge := start_nn _ s.pos.le
theorem edge_le : s.edge ≤ s.b := start_le s.m s.b

theorem before_edge {x : ℝ} (hx : 0 ≤ x) (h : x ≤ s.edge) : prim s.m x = 0 :=
  s.activity.before hx h

def paid : Prop := prim s.covered s.b = prim s.m s.b

theorem paid_prefix (h : s.paid) {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ s.b) :
    prim s.covered x = prim s.m x := by
  have ha := diff_le s.activity s.covered_profile h₁
    (s.covered_dom.mono fun _ ht he => ht ⟨he.1, he.2.trans_le h₂⟩)
  have hb := diff_le s.activity s.covered_profile h₂
    (s.covered_dom.mono fun _ ht he => ht ⟨h₁.trans_lt he.1, he.2⟩)
  rw [prim_zero, prim_zero, sub_zero, sub_zero] at ha
  unfold paid at h
  linarith

theorem Gap.early {s : Ranks} {l r : ℝ} (g : s.Gap l r) (h : s.paid) : r ≤ s.edge := by
  have he := g.coverage
  rw [s.paid_prefix h (g.ln.trans g.lt.le) g.rb,
    s.paid_prefix h g.ln (g.lt.le.trans g.rb), g.m_flat, sub_self] at he
  have hl := le_antisymm (le_of_not_gt fun hp =>
    (lt_min hp (sub_pos.mpr g.lt)).ne he) g.ln
  subst l
  exact s.activity.after_silence g.quiet g.rb

theorem interior (h : s.paid) {x : ℝ} (hx : x ∈ Ioo s.edge s.b) : x ∈ used s.m := by
  have h0 : 0 ∈ s.centres := Or.inl rfl
  have hx0 := s.edge_nn.trans_lt hx.1
  by_contra hn
  have hnc : x ∉ s.centres := fun hc => hn ((hc.resolve_left hx0.ne').1)
  obtain ⟨l, ⟨hl, hlx⟩, hmax⟩ := (s.compact_centres.inter_right isClosed_Iic).exists_isGreatest
    ⟨0, h0, hx0.le⟩
  obtain ⟨r, ⟨hr, hrx⟩, hmin⟩ := (s.compact_centres.inter_right isClosed_Ici).exists_isLeast
    ⟨s.b, s.last, hx.2.le⟩
  have h1 : l < x := lt_of_le_of_ne hlx (fun he => hnc (he ▸ hl))
  have h2 : x < r := lt_of_le_of_ne hrx (fun he => hnc (he.symm ▸ hr))
  have hl0 := (s.in_centres hl).1
  have hrb := (s.in_centres hr).2
  have g : s.Gap l r := by
    refine ⟨hl0, h1.trans h2, hrb, hl.imp_right fun he => he.1,
      (hr.resolve_left (hx0.trans h2).ne').1, ?_⟩
    intro t ht hu
    have hc : t ∈ s.centres := Or.inr ⟨hu, hl0.trans ht.1.le, ht.2.le.trans hrb⟩
    rcases le_total t x with h' | h'
    · exact ht.1.not_ge (hmax ⟨hc, h'⟩)
    · exact ht.2.not_ge (hmin ⟨hc, h'⟩)
  exact (hx.1.trans h2).not_ge (g.early h)

theorem terminal (h : s.paid) {v : ℝ} (h₁ : s.edge ≤ v) (h₂ : v ≤ s.b) :
    prim s.m v = v - s.edge := by
  have ht : ∀ᵐ u : ℝ, u ∈ Ioo s.edge v → s.covered u = 1 := by
    filter_upwards with u
    intro hu
    exact s.centre_full (Or.inr ⟨s.interior h ⟨hu.1, hu.2.trans_le h₂⟩,
      s.edge_nn.trans hu.1.le, hu.2.le.trans h₂⟩)
  have he := flat s.covered_profile h₁ ht
  rw [s.paid_prefix h (s.edge_nn.trans h₁) h₂, s.paid_prefix h s.edge_nn s.edge_le,
    s.before_edge s.edge_nn le_rfl, sub_zero, mul_one] at he
  exact he

theorem terminal_ae (h : s.paid) :
    ∀ᵐ u : ℝ, u ∈ Ioo s.edge s.b → s.m u = 1 := by
  have hc : Profile (fun _ => (1 : ℝ)) :=
    ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩
  have ht : ∀ᵐ u : ℝ, u ∈ Ioo s.edge s.b → 1 ≤ s.m u := by
    apply ae_of_differences hc s.activity s.edge_nn s.pos.le
    intro u v hu huv hv
    rw [s.terminal h hu.le (huv.trans hv).le, s.terminal h (hu.trans huv).le hv.le]
    simp only [prim, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  exact ht.mono (fun _ hu he => le_antisymm (s.activity.top _) (hu he))

end Ranks
end TerminalDensity

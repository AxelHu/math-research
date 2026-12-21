import TerminalDensity.Critical

/-! From the two scalar-channel bounds and the saturated location
digits to lower envelopes for both mass histories. -/

open Set
noncomputable section
namespace TerminalDensity.Ranks.Path

variable {s : Ranks} {source pin : ℝ} (z : s.Path source pin)
include z

theorem reverse (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) {v : ℝ} (hv : v ∈ Icc 0 (1-s.edge)) :
    z.Y 1 - z.Y (1-v) =
      s.k * v + ((s.p : ℝ) - s.k)*max (v-1/2) 0 + max (2*v-1) 0 := by
  rcases le_total v (1/2) with h | h
  · rw [z.last_angular hq he hs ⟨hv.1,h⟩, max_eq_right (by linarith : v-1/2 ≤ 0),
      max_eq_right (by linarith : 2*v-1 ≤ 0)]
    ring
  have ht := z.tight hq he hs
  obtain ⟨hb, _, _⟩ := z.boundary hq he
  have hh : 1-v ∈ Icc s.edge s.b := ⟨by linarith [hv.2], by linarith⟩
  have hl : 1-v ∈ Icc (0 : ℝ) 1 := ⟨s.edge_nn.trans hh.1, by linarith [hv.1]⟩
  have hlast := ht.after (show s.b ≤ 1 by linarith) hb.ge
  obtain ⟨hma, hxa⟩ := ht.rigid.2.1 _ hh
  have all := (z.equality_at hq he).2.2
  have h₁ := all 1 ⟨zero_le_one, le_rfl⟩
  have h₂ := all _ hl
  rw [max_eq_left (by linarith : 0 ≤ v-1/2), max_eq_left (by linarith : 0 ≤ 2*v-1)]
  rw [show s.b = 1/2 by linarith] at hlast
  linarith only [h₁, h₂, hma, hxa, hlast, z.ends, ht.mass, hb]

theorem pin_lower (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) {f : ℝ → ℝ}
    (hrest : ∀ v ∈ Icc 0 (1-s.edge), z.Y 1 - z.Y (1-v) +
      min v (1-2*s.edge) - max (2*v-1) 0 ≤ f v)
    {v : ℝ} (hv : v ∈ Icc 0 (1-s.edge)) :
    s.k * v + ((s.p : ℝ) - s.k)*max (v-1/2) 0 + min v (1-2*s.edge) ≤ f v := by
  linarith only [z.reverse hq he hs hv, hrest v hv]

theorem pin_early (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) {f : ℝ → ℝ}
    (hrest : ∀ v ∈ Icc 0 (1-s.edge), z.Y 1 - z.Y (1-v) +
      min v (1-2*s.edge) - max (2*v-1) 0 ≤ f v)
    (hup : ∀ v ∈ Icc 0 (1/2), f v ≤ z.Y 1 - z.Y (1-v) + v)
    {v : ℝ} (hv : v ∈ Icc 0 (min (1-2*s.edge) (1/2))) : f v = (s.k+1)*v := by
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hv.2
  have h₂ : v ∈ Icc (0 : ℝ) (1/2) := ⟨hv.1,h₁⟩
  have hl := hrest v ⟨hv.1, by linarith [s.edge_nn]⟩
  rw [min_eq_left h₀, max_eq_right (by linarith : 2*v-1 ≤ 0)] at hl
  linarith only [hl, hup _ h₂, z.last_angular hq he hs h₂]

theorem envelopes (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) (hfull : s.k = s.p) {g f : ℝ → ℝ}
    (hdown : ∀ v ∈ Icc 0 1, cum s.p s.X v + v ≤ g v)
    (hrest : ∀ v ∈ Icc 0 (1-s.edge), z.Y 1 - z.Y (1-v) +
      min v (1-2*s.edge) - max (2*v-1) 0 ≤ f v) (hf : MonotoneOn f (Icc 0 1))
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    min ((s.p+1)*v) (v + s.p*s.edge) ≤ g v ∧
      min (min ((s.p+1)*v) (s.p*v+1-2*s.edge)) pin ≤ f v := by
  have ht := z.tight hq he hs
  have hb := (z.boundary hq he).1
  constructor
  · have hd := hdown _ hv
    rcases le_total v s.edge with ha | ha
    · rw [ht.before hv.1 ha, hfull] at hd
      exact (min_le_left _ _).trans (by linarith)
    apply (min_le_right _ _).trans
    rcases le_total v s.b with hh | hh
    · rw [(ht.rigid.2.1 v ⟨ha,hh⟩).2, hfull] at hd
      linarith
    · rw [ht.after hh (hv.2.trans_eq hb.symm), hfull, sub_self] at hd
      linarith
  · rcases le_total v (1-s.edge) with ha | ha
    · apply (min_le_left _ _).trans
      have h := z.pin_lower hq he hs hrest (v := v) ⟨hv.1, ha⟩
      rw [hfull, sub_self] at h
      rcases le_total v (1-2*s.edge) with h₁ | h₁
      · rw [min_eq_left h₁] at h
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h₁] at h
        exact (min_le_right _ _).trans (by linarith)
    · have hw : 1-s.edge ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.edge_lt], by linarith [s.edge_nn]⟩
      have h := z.pin_lower hq he hs hrest (v := 1-s.edge) ⟨hw.1, le_rfl⟩
      have hp := (z.critical_pair hq he hs).2
      rw [hfull] at hp
      rw [hfull, sub_self, min_eq_right (by linarith [s.edge_nn] :
        1-2*s.edge ≤ 1-s.edge)] at h
      exact (min_le_right _ _).trans (le_trans (by linarith only [hp,h]) (hf hw hv ha))

end TerminalDensity.Ranks.Path

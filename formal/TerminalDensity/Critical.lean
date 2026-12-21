import TerminalDensity.Threshold

/-! Identification of the critical pair and of the early
cell-mass profiles once the scalar-channel inequalities are given. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

namespace Path
variable {s : Ranks} {source pin : ℝ} (z : s.Path source pin)
include z

theorem critical_pair (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) :
    source = 1 + ((s.p : ℝ) - s.k) / 2 + s.k*s.edge ∧
    pin = ((s.p : ℝ) + 2 + s.k) / 2 - (s.k + 2)*s.edge := by
  have h := z.tight hq he hs
  obtain ⟨hb, hm, _⟩ := z.boundary hq he
  have huy : s.b ≤ 1 := by linarith
  have hx := h.after huy hb.ge
  rw [(z.equality_at hq he).1] at hx
  have hlin : ((s.p : ℝ) - s.k) * (1-s.b) = ((s.p : ℝ) - s.k) / 2 := by
    rw [show 1-s.b = 1/2 by linarith]
    ring
  rw [hlin] at hx
  constructor <;> linarith only [hx, h.mass, hm, hb]

theorem positive_edge (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) (hsrc : (s.p : ℝ) < 2*source) (hk : 2 ≤ s.k) :
    0 < s.edge ∧ s.edge < 1/2 := by
  have h := z.tight hq he hs
  have hn : (2 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hk
  have hb := (z.boundary hq he).1
  have hc := (z.critical_pair hq he hs).1
  refine ⟨lt_of_le_of_ne s.edge_nn ?_, by linarith [h.edge_lt]⟩
  intro hz
  rw [← hz, mul_zero] at hc
  linarith

theorem mass_source (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) {g : ℝ → ℝ}
    (hdown : ∀ v ∈ Icc 0 1, cum s.p s.X v + v ≤ g v)
    (hup : ∀ v ∈ Icc 0 1, g v ≤ cum s.p s.A v + v)
    {v : ℝ} (hv : v ∈ Icc 0 s.edge) : g v = (s.k+1)*v := by
  have h := z.tight hq he hs
  have hv' : v ∈ Icc (0 : ℝ) 1 :=
    ⟨hv.1, by linarith [hv.2, h.edge_lt, z.half_time]⟩
  have hx := h.before hv.1 hv.2
  have ha := h.initial_A hv.1 hv.2
  linarith [hdown v hv', hup v hv']

theorem last_angular (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) {v : ℝ} (hv : v ∈ Icc 0 (1/2)) :
    z.Y 1 - z.Y (1-v) = s.k * v := by
  have h := z.tight hq he hs
  obtain ⟨hb, _, _⟩ := z.boundary hq he
  have ht : 1-v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h₁ : s.b ≤ 1-v := by linarith [hv.2]
  have h₂ : 1-v ≤ 2*s.b := by linarith [hv.1]
  have hm := le_antisymm (s.activity.rise ht.2)
    (z.ends.trans_le (s.activity.rise h₁))
  have all := (z.equality_at hq he).2.2
  have htop := all 1 ⟨zero_le_one, le_rfl⟩
  have hstart := all (1-v) ht
  have hf := h.after (show s.b ≤ 1 by linarith) hb.ge
  have hg := h.after h₁ h₂
  linarith only [htop, hstart, hm, hf, hg]

end Path
end TerminalDensity.Ranks

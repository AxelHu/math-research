import TerminalDensity.Tight

/-! A first output deficit strictly before the end costs twice
the active mass in the corresponding rank. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def fee (i : ℕ) : ℝ := prim (s.G i) s.b - prim (s.A i) s.edge

theorem G_inc (i : ℕ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ s.b) :
    prim (s.A i) r - prim (s.A i) l ≤ prim (s.G i) r - prim (s.G i) l :=
  diff_le (s.input i) (s.G_profile i) hlr ((s.G_dom i).mono
    fun _ ht hy => ht ⟨hl.trans_lt hy.1, hy.2.trans_le hr⟩)

theorem fee_nn (i : ℕ) : 0 ≤ s.fee i := by
  have he := s.G_inc i le_rfl s.pos.le le_rfl
  rw [prim_zero, prim_zero] at he
  exact sub_nonneg.mpr (((s.input i).rise s.edge_le).trans (by linarith))

theorem full_fee {i : ℕ} (he : s.stop i = s.b) : s.b - s.edge ≤ s.fee i := by
  unfold fee
  rw [s.G_before i s.pos.le he.ge]
  exact sub_le_sub_left ((s.input i).cap s.edge_nn) _

namespace Tight
variable {s : Ranks} (h : s.Tight)
include h

theorem shadow {t : ℝ} {i : ℕ} (ht : 0 < t) (hp : 0 < s.A i t)
    (he : Sees (s.A i) (s.B i) s.m t) :
    ∀ᵐ v : ℝ, t < v → v < s.b → v < t + 2*(s.b-s.edge) → s.G i v = 1 := by
  have hx := (quasiMeasurePreserving_sub_left volume (2*s.b)).ae
    (half_add_ae (s.terminal_ae h.paid) t)
  have hr := (quasiMeasurePreserving_sub_left volume (2*s.b)).ae
    (half_add_ae he t)
  filter_upwards [hx, hr] with v hv hu
  intro h1 h2 h3
  have hq : ((2*s.b-v)+t)/2 ∈ Ioo s.edge s.b :=
    ⟨by linarith, by linarith⟩
  have hd := hu ht (by linarith) (s.interior h.paid hq) hp
  rw [hv hq, min_eq_left (by linarith : 1 ≤ s.A i t + 1),
    show 2*((2*s.b-v+t)/2)-t = 2*s.b-v by ring] at hd
  exact le_antisymm ((s.G_profile i).top _) hd

theorem silent_strip {i : ℕ} (hl : s.stop i < s.b) :
    ∀ᵐ t : ℝ, t ∈ Ioo (s.stop i - 2*(s.b-s.edge)) (s.stop i) →
      0 < t → s.A i t = 0 := by
  filter_upwards [(s.rows i).sees] with t ht
  intro ht' hp
  refine le_antisymm (le_of_not_gt ?_) ((s.input i).nn _)
  intro ha
  let F := Ioo t (min s.b (t + 2*(s.b-s.edge)))
  have hsub : used (s.shortfall i) ⊆ Fᶜ := by
    apply (s.short_profile i).used_of_ae isOpen_Ioo.isClosed_compl
    filter_upwards [h.shadow hp ha ht] with v hv
    intro _ hv' hm
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hm.2
    exact hv'.ne' (sub_eq_zero.mpr (Eq.symm (hv hm.1 h1 h2)))
  have hm : s.stop i ∈ used (s.shortfall i) := start_used hl
  exact hsub hm ⟨ht'.2, lt_min hl (by linarith [ht'.1])⟩

theorem double_fee {i : ℕ} (hi : i < s.k) (hl : s.stop i < s.b) :
    2*(s.b-s.edge) ≤ s.fee i := by
  have hgap := (min_le_iff.mp (h.early_full hi)).resolve_right hl.not_ge
  let a := s.stop i - 2*(s.b-s.edge)
  have ha : 0 ≤ a := sub_nonneg.mpr hgap
  have has : a ≤ s.stop i := sub_le_self _ (by linarith [h.edge_lt])
  have he := flat (s.input i) has (c := 0)
    ((h.silent_strip hl).mono fun _ ht ht' => ht ht' (ha.trans_lt ht'.1))
  have hstart := s.G_inc i le_rfl ha (has.trans hl.le)
  rw [prim_zero, prim_zero] at hstart
  have hend := s.G_inc i (s.stop_nn i) hl.le le_rfl
  have hstart' := s.G_before i ha has
  have hend' := s.G_before i (s.stop_nn i) le_rfl
  unfold fee
  have halg : s.stop i - a = 2*(s.b-s.edge) := by unfold a; ring
  linarith only [halg, he, hstart, hstart', hend, hend', (s.input i).rise s.edge_le]

theorem low_fee {i : ℕ} (hi : i < s.k) : s.b - s.edge ≤ s.fee i := by
  rcases (s.stop_le i).eq_or_lt with he | hl
  · exact s.full_fee he
  · linarith [h.double_fee hi hl, h.edge_lt]

end Tight
end TerminalDensity.Ranks

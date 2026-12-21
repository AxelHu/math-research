import TerminalDensity.Interval

/-! Structural consequences of equality with positive activity. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

structure Tight : Prop where
  large : (s.p : ℝ) < 2*s.q
  matchZ : s.Z ≤ (s.k : ℝ) * prim s.m s.b
  positive : 0 < prim s.m s.b

def G (i : ℕ) (t : ℝ) : ℝ := s.B i (2*s.b-t)
def shortfall (i : ℕ) (t : ℝ) : ℝ := 1 - s.G i t
def stop (i : ℕ) : ℝ := start (s.shortfall i) s.b

theorem G_profile (i : ℕ) : Profile (s.G i) := (s.output i).reflect _
theorem short_profile (i : ℕ) : Profile (s.shortfall i) := (s.G_profile i).om
theorem stop_nn (i : ℕ) : 0 ≤ s.stop i := start_nn _ s.pos.le
theorem stop_le (i : ℕ) : s.stop i ≤ s.b := start_le _ _
theorem G_before (i : ℕ) {v : ℝ} (hv : 0 ≤ v) (ht : v ≤ s.stop i) :
    prim (s.G i) v = v := by
  have he := (s.G_profile i).om_diff 0 v
  have hz := (s.short_profile i).before hv ht
  change prim (s.shortfall i) v - _ = _ at he
  rw [hz, prim_zero, prim_zero] at he
  linarith

theorem G_dom (i : ℕ) :
    ∀ᵐ u : ℝ, u ∈ Ioo 0 s.b → s.A i u ≤ s.G i u :=
  (s.rows i).centre s.live

namespace Tight
variable {s : Ranks} (h : s.Tight)
include h

theorem paid : s.paid := (s.all_paid h.large h.matchZ).2.1

theorem edge_lt : s.edge < s.b := by
  have ht := s.terminal h.paid s.edge_le le_rfl
  linarith [h.positive]

theorem mass : prim s.m s.b = s.b - s.edge :=
  s.terminal h.paid s.edge_le le_rfl

theorem high (i : ℕ) (hi : s.k ≤ i) (hp : i < s.p) : s.H i = s.b := by
  have he := s.later_eq (Finset.mem_Ico.mpr ⟨hi, hp⟩) (s.all_paid h.large h.matchZ).1
  rcases le_total s.edge (s.H i) with hl | hl
  · linarith [s.terminal h.paid hl (s.H_le i), h.mass]
  · exact (h.positive.ne (by rw [← he, s.before_edge (s.H_nn i) hl])).elim

theorem high_empty (i : ℕ) (hi : s.k ≤ i) (hp : i < s.p) :
    ∀ᵐ v : ℝ, v ∈ Ioo 0 s.b → s.A i v = 0 := by
  filter_upwards [(s.input i).start_bound s.b] with v hv
  intro hx
  have hh : start (s.A i) s.b = s.b := h.high i hi hp
  exact le_antisymm (le_of_not_gt (fun hpos => hx.2.not_ge
    (hh ▸ hv hx.1 hpos))) ((s.input i).nn _)

theorem early_full {i : ℕ} (hi : i < s.k) :
    min (2*(s.b-s.edge)) s.b ≤ s.stop i := by
  have he := s.first_zero hi
  have hf := (s.rows i).from_start (start_used (he.trans_lt s.pos)) s.pos.le
  rw [he] at hf
  apply (s.short_profile i).after_silence _ (min_le_right _ _)
  have hm := (quasiMeasurePreserving_sub_left volume (2*s.b)).ae
    (half_add_ae (s.terminal_ae h.paid) 0)
  have hr := (quasiMeasurePreserving_sub_left volume (2*s.b)).ae (half_add_ae hf 0)
  filter_upwards [hm, hr] with y hy ht
  intro hy'
  have h2 := lt_min_iff.mp hy'.2
  have hu : ((2*s.b-y)+0)/2 ∈ Ioo s.edge s.b :=
    ⟨by linarith [h2.1], by linarith [hy'.1]⟩
  have hl := ht (show ((2*s.b-y)+0)/2 ∈ Ioo 0 s.b from ⟨s.edge_nn.trans_lt hu.1, hu.2⟩)
  rw [hy hu, show 2 * ((2*s.b-y+0)/2) - 0 = 2*s.b-y by ring] at hl
  exact sub_eq_zero.mpr (le_antisymm hl ((s.output i).top _))

end Tight
end TerminalDensity.Ranks

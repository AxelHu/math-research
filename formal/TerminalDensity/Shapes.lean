import TerminalDensity.Switch

/-! Exact slopes of the three pieces, in integral form.
The true input information can be recovered on the first piece
by sandwiching it between the spatial and integer input profiles. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

namespace Tight
variable {s : Ranks} (h : s.Tight)
include h

theorem initial_A {v : ℝ} (hv : 0 ≤ v) (ha : v ≤ s.edge) :
    cum s.p s.A v = s.k * v := by
  rw [← s.sum_step]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with hki
  · have hd := (s.input i).delta_le ha
    linarith only [hd, h.full_A hki, (s.input i).cap hv]
  · exact (s.input i).before hv (ha.trans (s.edge_le.trans_eq
      (h.high i (le_of_not_gt hki) (Finset.mem_range.mp hi)).symm))

theorem final_B {u v : ℝ} (hu : s.b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*s.b) :
    (s.k : ℝ) * (v-u) ≤ cum s.p s.B v - cum s.p s.B u := by
  unfold cum
  rw [← s.sum_step, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · have he : prim (s.G i) (2*s.b-u) - prim (s.G i) (2*s.b-v) =
        prim (s.B i) v - prim (s.B i) u := by
      simpa only [sub_sub_cancel] using (s.output i).reflect_diff s.b (2*s.b-v) (2*s.b-u)
    rw [h.full_G hi (by linarith) (by linarith), h.full_G hi (by linarith) (by linarith)] at he
    linarith
  · exact sub_nonneg.mpr ((s.output i).rise huv)

theorem last_cap {u v : ℝ} (hu : s.b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*s.b) :
    cum s.p s.X v - cum s.p s.X u ≤ ((s.p : ℝ) - s.k) * (v-u) := by
  linarith only [h.final_B hu huv hv, s.cap_XB (s.pos.le.trans hu) huv hv]

theorem at_edge : cum s.p s.X s.edge = s.k * s.edge := by
  have ht := h.matchZ
  rw [Z, h.mass] at ht
  have ha := s.cap_X le_rfl s.edge_nn (by linarith [h.edge_lt, s.pos])
  rw [cum_zero, cum_zero, h.initial_A s.edge_nn le_rfl] at ha
  have hf := h.last_cap le_rfl (by linarith [s.pos] : s.b ≤ 2*s.b) le_rfl
  linarith only [ht, ha, hf, h.middle s.edge_le le_rfl]

theorem before {v : ℝ} (hv : 0 ≤ v) (ha : v ≤ s.edge) :
    cum s.p s.X v = s.k * v := by
  have h₁ := s.cap_X le_rfl hv (by linarith [h.edge_lt, s.pos])
  have h₂ := s.cap_X hv ha (by linarith [h.edge_lt, s.pos])
  rw [cum_zero, cum_zero, h.initial_A hv ha] at h₁
  rw [h.at_edge, h.initial_A s.edge_nn le_rfl, h.initial_A hv ha] at h₂
  linarith

theorem after {v : ℝ} (hv : s.b ≤ v) (he : v ≤ 2*s.b) :
    cum s.p s.X v = s.k * s.edge + ((s.p : ℝ) - s.k) * (v-s.b) := by
  have ht := h.matchZ
  rw [Z, h.mass] at ht
  have hmid := h.middle s.edge_le le_rfl
  linarith only [h.last_cap le_rfl hv he, h.last_cap hv he le_rfl, hmid, h.at_edge, ht]

theorem rigid :
    (∀ v ∈ Icc 0 s.edge, prim s.m v = 0 ∧ cum s.p s.X v = s.k * v ∧
      cum s.p s.A v = s.k * v) ∧
    (∀ v ∈ Icc s.edge s.b, prim s.m v = v - s.edge ∧ cum s.p s.X v = s.k * s.edge) ∧
    (∀ v ∈ Icc s.b (2*s.b), cum s.p s.X v =
      s.k * s.edge + ((s.p : ℝ) - s.k) * (v-s.b)) := by
  refine ⟨fun v hv => ⟨s.before_edge hv.1 hv.2, h.before hv.1 hv.2,
    h.initial_A hv.1 hv.2⟩, ?_, fun v hv => h.after hv.1 hv.2⟩
  exact fun _ hv => ⟨s.terminal h.paid hv.1 hv.2, (h.middle hv.1 hv.2).trans h.at_edge⟩

end Tight
end TerminalDensity.Ranks

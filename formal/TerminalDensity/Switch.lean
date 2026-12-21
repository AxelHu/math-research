import TerminalDensity.Deficit

/-! Equality in the summed fee forces all low output ranks to
be full, and all high input ranks to start after the horizon. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

theorem total_fee :
    ∑ i ∈ Finset.range s.p, s.fee i =
      cum s.p s.B (2*s.b) - cum s.p s.B s.b - cum s.p s.A s.edge := by
  unfold fee cum
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := (s.output i).reflect_diff s.b 0 s.b
  rw [prim_zero, sub_zero, sub_zero, show 2*s.b-s.b = s.b by ring] at h
  exact h

theorem cap_X {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*s.b) :
    cum s.p s.X r - cum s.p s.X l ≤ cum s.p s.A r - cum s.p s.A l := by
  rw [cum_diff s.spatial, cum_diff s.input]
  exact mono_interval hlr (rate_integrable s.spatial _ _ _) (rate_integrable s.input _ _ _)
    (s.cap_in.mono fun _ hx h => hx ⟨hl.trans_lt h.1, h.2.trans_le hr⟩)

theorem cap_XB {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*s.b) :
    cum s.p s.X r - cum s.p s.X l + (cum s.p s.B r - cum s.p s.B l) ≤
      (r-l) * s.p := by
  have hx := rate_integrable s.spatial s.p l r
  have hb := rate_integrable s.output s.p l r
  have he : (∫ u in l..r, rate s.p s.X u + rate s.p s.B u) ≤ ∫ _ in l..r, (s.p : ℝ) :=
    mono_interval hlr (hx.add hb) intervalIntegrable_const
      (s.cap_out.mono fun _ hu h => hu ⟨hl.trans_lt h.1, h.2.trans_le hr⟩)
  rw [intervalIntegral.integral_add hx hb, ← cum_diff s.spatial, ← cum_diff s.output,
    intervalIntegral.integral_const, smul_eq_mul] at he
  exact he

theorem sum_step (c : ℝ) :
    ∑ i ∈ Finset.range s.p, (if i < s.k then c else 0) = (s.k : ℝ) * c := by
  have he : (Finset.range s.p).filter (fun i => i < s.k) = Finset.range s.k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le s.kmax, h⟩⟩
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

namespace Tight
variable {s : Ranks} (h : s.Tight)
include h

theorem inactive_X : ∀ᵐ u : ℝ, u ∈ Ioo s.edge s.b → rate s.p s.X u = 0 := by
  filter_upwards [s.credit, s.cap_out, s.terminal_ae h.paid] with u hu hx hm
  intro ht
  have ht' : u ∈ Ioo 0 (2*s.b) := ⟨s.edge_nn.trans_lt ht.1, by linarith [ht.2, s.pos]⟩
  have he : (s.p : ℝ) ≤ rate s.p s.B u := by
    have hs : (∑ _i ∈ Finset.range s.p, (1 : ℝ)) ≤ rate s.p s.B u :=
      Finset.sum_le_sum fun i hi => (hm ht).symm.trans_le (hu ht' i (Finset.mem_range.mp hi))
    simpa using hs
  exact le_antisymm (by linarith only [hx ht', he])
    (Finset.sum_nonneg fun i _ => (s.spatial i).nn _)

theorem middle {x : ℝ} (hx : s.edge ≤ x) (hb : x ≤ s.b) :
    cum s.p s.X x = cum s.p s.X s.edge := by
  have hi := rate_integrable s.spatial s.p s.edge x
  have he : (∫ u in s.edge..x, rate s.p s.X u) ≤ ∫ _ in s.edge..x, (0 : ℝ) :=
    mono_interval hx hi intervalIntegrable_const (h.inactive_X.mono
      fun _ hu hv => (hu ⟨hv.1, hv.2.trans_le hb⟩).le)
  have hz : 0 ≤ ∫ u in s.edge..x, rate s.p s.X u :=
    intervalIntegral.integral_nonneg hx fun _ _ =>
      Finset.sum_nonneg fun i _ => (s.spatial i).nn _
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp ((cum_diff s.spatial _ _ _).trans (le_antisymm he hz))

theorem total_upper : ∑ i ∈ Finset.range s.p, s.fee i ≤ s.Z := by
  have hxb := s.cap_XB s.pos.le (by linarith [s.pos] : s.b ≤ 2*s.b) le_rfl
  have hxa := s.cap_X le_rfl s.edge_nn (by linarith [h.edge_lt, s.pos])
  rw [cum_zero, cum_zero] at hxa
  rw [s.total_fee]
  unfold Z
  linarith only [hxb, hxa, h.middle s.edge_le le_rfl]

theorem all_fees (i : ℕ) (hi : i < s.p) :
    s.fee i = if i < s.k then s.b - s.edge else 0 := by
  let f := fun i => s.fee i - (if i < s.k then s.b - s.edge else 0)
  have hf (j : ℕ) : 0 ≤ f j := by
    unfold f
    split_ifs with hj
    · exact sub_nonneg.mpr (h.low_fee hj)
    · simpa using s.fee_nn j
  have he := Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_range.mpr hi)
  apply sub_eq_zero.mp
  change f i = 0
  refine le_antisymm (he.trans ?_) (hf i)
  unfold f
  rw [Finset.sum_sub_distrib, s.sum_step, ← h.mass]
  exact sub_nonpos.mpr (h.total_upper.trans h.matchZ)

theorem no_stop {i : ℕ} (hi : i < s.k) : s.stop i = s.b := by
  refine (s.stop_le i).eq_or_lt.resolve_right ?_
  intro ht
  have he := h.all_fees i (hi.trans_le s.kmax)
  rw [if_pos hi] at he
  linarith only [h.double_fee hi ht, he, h.edge_lt]

theorem full_G {i : ℕ} (hi : i < s.k) {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ s.b) :
    prim (s.G i) v = v :=
  s.G_before i hv (hb.trans_eq (h.no_stop hi).symm)

theorem full_A {i : ℕ} (hi : i < s.k) :
    prim (s.A i) s.edge = s.edge := by
  have he := h.all_fees i (hi.trans_le s.kmax)
  rw [if_pos hi, fee, h.full_G hi s.pos.le le_rfl] at he
  linarith

end Tight
end TerminalDensity.Ranks

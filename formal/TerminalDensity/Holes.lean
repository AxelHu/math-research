import TerminalDensity.Doubled

/-! Disjoint use of the reflected row and the shifted charge
inside each doubled complementary interval. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

structure Gap (s : Ranks) (l r : ℝ) : Prop where
  ln : 0 ≤ l
  lt : l < r
  rb : r ≤ s.b
  left : l = 0 ∨ l ∈ used s.m
  right : r ∈ used s.m
  hole : EmptyOn (used s.m) l r

namespace Gap
variable {s : Ranks} {l r : ℝ} (g : s.Gap l r)

include g

theorem quiet : ∀ᵐ y : ℝ, y ∈ Ioo l r → s.m y = 0 :=
  s.activity.no_mass g.ln g.hole

theorem no_R (i : ℕ) :
    ∀ᵐ y : ℝ, y ∈ Ioo (2*l) r → s.R i y = 0 := by
  filter_upwards [g.quiet, half_add_ae g.quiet (s.H i)] with y hy hu
  intro he
  rw [R, shifted]
  split_ifs with hik hleft hright
  · rfl
  · exact hy ⟨by linarith [g.ln, he.1], he.2⟩
  · apply hu
    constructor <;> linarith [s.H_nn i, he.1, he.2]
  · rfl

theorem disjoint (i : ℕ) :
    ∀ᵐ y : ℝ, y ∈ Ioo (max (2*l) r) (2*r) →
      0 < s.A i (2*r-y) → s.R i y = 0 := by
  have hs := (quasiMeasurePreserving_sub_left volume (2*r)).ae
    ((s.input i).start_bound s.b)
  filter_upwards [hs, half_add_ae g.quiet (s.H i), not_ae_point (2*r-s.H i)]
    with y hy hu he
  intro he' hp
  have h1 : s.H i ≤ 2*r-y := hy (sub_pos.mpr he'.2) hp
  obtain ⟨h2, h3⟩ := max_lt_iff.mp he'.1
  have h4 : y + s.H i < 2*r := lt_of_le_of_ne (by linarith) (fun h => he (by linarith))
  rw [R, shifted]
  split_ifs with hik hleft hright
  · rfl
  · linarith
  · exact hu ⟨by linarith [s.H_nn i], by linarith⟩
  · rfl

theorem pay (i : ℕ) (hi : i < s.p) :
    ∀ᵐ y : ℝ, y ∈ Ioo (max (2*l) r) (2*r) →
      s.A i (2*r-y) + s.R i y ≤ s.B i y := by
  have hr := (quasiMeasurePreserving_sub_left volume (2*r)).ae ((s.rows i).centre g.right)
  filter_upwards [hr, g.disjoint i, s.R_bound i hi] with y hy hd hb
  intro hy'
  have hyr := (max_lt_iff.mp hy'.1).2
  rcases lt_or_ge 0 (s.A i (2*r-y)) with h | h
  · have hp : 2*r-y ∈ Ioo 0 r := ⟨sub_pos.mpr hy'.2, by linarith⟩
    rw [hd hy' h, add_zero]
    simpa only [sub_sub_cancel] using hy hp
  · exact (add_le_of_nonpos_left h).trans
      (hb ⟨by linarith [g.ln, g.lt], by linarith [g.rb, hy'.2]⟩)

theorem first_half :
    ∀ᵐ y : ℝ, y ∈ Ioo (2*l) r →
      rate s.p s.X y + rate s.p s.R y ≤ rate s.p s.A y := by
  filter_upwards [ae_all_iff.mpr g.no_R, s.cap_in] with y hy hx
  intro h
  have hz : rate s.p s.R y = 0 := Finset.sum_eq_zero fun i _ => hy i h
  rw [hz, add_zero]
  exact hx ⟨by linarith [g.ln, h.1], by linarith [g.rb, g.ln, g.lt, h.2]⟩

theorem second_half :
    ∀ᵐ y : ℝ, y ∈ Ioo (max (2*l) r) (2*r) →
      rate s.p s.X y + rate s.p s.R y + rate s.p s.A (2*r-y) ≤ s.p := by
  have ha : ∀ᵐ y : ℝ, ∀ i < s.p, y ∈ Ioo (max (2*l) r) (2*r) →
      s.A i (2*r-y) + s.R i y ≤ s.B i y :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (g.pay i)
  filter_upwards [ha, s.cap_out] with y hy hx
  intro h
  have hs : rate s.p s.A (2*r-y) + rate s.p s.R y ≤ rate s.p s.B y := by
    unfold rate
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => hy i (Finset.mem_range.mp hi) h
  have hd : y ∈ Ioo 0 (2*s.b) := ⟨by linarith [g.ln, (max_lt_iff.mp h.1).1],
    by linarith [h.2, g.rb]⟩
  linarith only [hs, hx hd]

end Gap
end TerminalDensity.Ranks

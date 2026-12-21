import TerminalDensity.Shapes

/-! The last active time and the two information paths.
The upper bound on their sum is imposed on intervals, not as
an assumption on the cost at the last centre. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

structure Path (s : Ranks) (source pin : ℝ) where
  Y : ℝ → ℝ
  begin_zero : Y 0 = 0
  half_time : 2*s.b ≤ 1
  ends : prim s.m 1 = prim s.m s.b
  source_floor : source - 1 ≤ cum s.p s.X 1
  pin_floor : pin ≤ Y 1
  intervals : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    cum s.p s.X v - cum s.p s.X u + (Y v - Y u) ≤
      s.p * (v-u) + 2*(prim s.m v - prim s.m u)
  suffix : ∀ v ∈ Icc 0 1, s.q * (1-v) ≤ Y 1 - Y v

def test (s : Ranks) (source pin : ℝ) : ℝ :=
  2*source - s.p - 2 + s.k * (source + pin - s.p - 1)

namespace Path
variable {s : Ranks} {source pin : ℝ} (z : s.Path source pin)
include z

theorem master :
    cum s.p s.X 1 + z.Y 1 ≤ s.p + 2*prim s.m s.b := by
  have h := z.intervals 0 1 le_rfl zero_le_one le_rfl
  rw [z.begin_zero, z.ends, cum_zero, prim_zero] at h
  linarith

theorem active_floor : source + pin - s.p - 1 ≤ 2*prim s.m s.b := by
  linarith only [z.master, z.source_floor, z.pin_floor]

theorem tail_bound : cum s.p s.X 1 - cum s.p s.X (2*s.b) ≤
    (s.p - s.q) * (1 - 2*s.b) := by
  have hn : 0 ≤ 2*s.b := by linarith [s.pos]
  have h := z.intervals (2*s.b) 1 hn z.half_time le_rfl
  rw [z.ends] at h
  linarith only [h, z.suffix _ ⟨hn, z.half_time⟩,
    s.activity.rise (by linarith [s.pos] : s.b ≤ 2*s.b)]

theorem before_cost :
    2*source - s.p - 2 + 2*s.Z + (2*s.q-s.p)*(1-2*s.b) ≤ 0 := by
  unfold Z
  linarith only [z.source_floor, z.tail_bound]

theorem obstruction (hq : (s.p : ℝ) ≤ 2*s.q) :
    s.test source pin + (2*s.q-s.p)*(1-2*s.b) ≤ 0 := by
  unfold test
  linarith only [z.before_cost, s.primary hq,
    mul_le_mul_of_nonneg_left z.active_floor (Nat.cast_nonneg s.k)]

theorem low_obstruction (hq : 2*s.q ≤ (s.p : ℝ)) :
    2*source - s.p - 2 + ((s.k : ℝ) + (s.p - 2*s.q)) *
      (source + pin - s.p - 1) ≤ s.p - 2*s.q := by
  have hn := add_nonneg (Nat.cast_nonneg s.k) (sub_nonneg.mpr hq)
  linarith only [z.before_cost, s.signed hq, mul_le_mul_of_nonneg_left z.active_floor hn]

theorem low_pin (hq : 2*s.q ≤ (s.p : ℝ)) (he : s.q = pin) :
    source + pin ≤ s.p + 1 := by
  have h := z.low_obstruction hq
  rw [← he] at h ⊢
  by_contra! hp
  have hn : 0 < (s.k : ℝ) + (s.p - 2*s.q) + 2 :=
    add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg s.k) (sub_nonneg.mpr hq))
      (by norm_num)
  linarith only [h, mul_pos hn (show 0 < source + s.q - s.p - 1 by linarith)]

theorem boundary (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin) :
    2*s.b = 1 ∧ 2*prim s.m s.b = source + pin - s.p - 1 ∧
      s.Z = (s.k : ℝ) * prim s.m s.b := by
  have hh := z.obstruction hq.le
  have hl : 2*s.b = 1 := by
    refine z.half_time.eq_or_lt.resolve_right ?_
    intro h
    linarith only [hh, he, mul_pos (sub_pos.mpr hq) (sub_pos.mpr h)]
  have h1 := z.before_cost
  rw [hl, sub_self, mul_zero] at h1
  unfold test at he
  have hk : 0 < (s.k : ℝ) := Nat.cast_pos.mpr s.kp
  have hm := s.primary hq.le
  have ht : 2*prim s.m s.b = source + pin - s.p - 1 := by
    refine le_antisymm (le_of_not_gt ?_) z.active_floor
    intro h
    linarith only [h1, he, hm, mul_lt_mul_of_pos_left h hk]
  exact ⟨hl, ht, le_antisymm (by rw [← ht] at he; linarith only [h1, he]) hm⟩

theorem equality_at (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin) :
    cum s.p s.X 1 = source - 1 ∧ z.Y 1 = pin ∧
    ∀ v ∈ Icc 0 1, cum s.p s.X v + z.Y v = s.p * v + 2*prim s.m v := by
  obtain ⟨_, ht, _⟩ := z.boundary hq he
  have hm := z.master
  have hx := z.source_floor
  have hy := z.pin_floor
  refine ⟨by linarith, by linarith, ?_⟩
  intro v hv
  have h₁ := z.intervals 0 v le_rfl hv.1 hv.2
  have h₂ := z.intervals v 1 hv.1 hv.2 le_rfl
  rw [z.begin_zero, cum_zero, prim_zero] at h₁
  rw [z.ends] at h₂
  linarith

theorem tight (hq : (s.p : ℝ) < 2*s.q) (he : 0 ≤ s.test source pin)
    (hs : s.p + 1 < source + pin) : s.Tight := by
  obtain ⟨_, ht, hz⟩ := z.boundary hq he
  exact ⟨hq, hz.le, by linarith⟩

end Path
end TerminalDensity.Ranks

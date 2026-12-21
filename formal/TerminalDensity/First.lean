import TerminalDensity.CrossingCost

/-! The full first-occurrence inequality. The integral of covered
is the length of the compact union of the intervals [u,2u] inside
the horizon. This includes the corrections on every gap. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def Z : ℝ := s.p * s.b - cum s.p s.X (2*s.b)

theorem first_occurrence :
    (s.k : ℝ) * prim s.m s.b + s.later +
      (2*s.q-s.p) * (prim s.covered s.b - prim s.m s.b) + 2 * prim s.extra s.b ≤ s.Z := by
  have ht := s.cost_nonneg
  unfold cost spent at ht
  rw [s.total_R] at ht
  unfold Z
  linarith only [ht]

theorem primary (hq : (s.p : ℝ) ≤ 2*s.q) : (s.k : ℝ) * prim s.m s.b ≤ s.Z := by
  linarith only [s.first_occurrence, s.later_nn,
    mul_nonneg (sub_nonneg.mpr hq) s.credit_nn, s.extra_profile.pos s.pos.le]

theorem signed (hq : 2*s.q ≤ (s.p : ℝ)) :
    ((s.k : ℝ) + (s.p - 2*s.q)) * prim s.m s.b - (s.p - 2*s.q) * s.b ≤ s.Z := by
  have hb : prim s.covered s.b ≤ s.b := by
    have ht := s.covered_profile.om.pos s.pos.le
    have he := s.covered_profile.om_diff 0 s.b
    simp only [prim_zero] at he
    linarith
  linarith only [s.first_occurrence, s.later_nn, s.extra_profile.pos s.pos.le,
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb)]

theorem all_paid (hq : (s.p : ℝ) < 2*s.q) (he : s.Z ≤ (s.k : ℝ) * prim s.m s.b) :
    s.later = 0 ∧ prim s.covered s.b = prim s.m s.b ∧ prim s.extra s.b = 0 := by
  have hh := s.first_occurrence
  have he0 := s.extra_profile.pos s.pos.le
  have hl := s.later_nn
  have hc := mul_nonneg (sub_nonneg.mpr hq.le) s.credit_nn
  refine ⟨by linarith, ?_, by linarith⟩
  by_contra h
  have hp := lt_of_le_of_ne (sub_nonneg.mp s.credit_nn) (Ne.symm h)
  linarith only [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hp), he0, hl, he, hh]

theorem later_eq {i : ℕ} (hi : i ∈ Finset.Ico s.k s.p) (he : s.later = 0) :
    prim s.m (s.H i) = prim s.m s.b := by
  have h : 0 ≤ prim s.m s.b - prim s.m (s.H i) :=
    sub_nonneg.mpr (s.activity.rise (s.H_le i))
  have hle : prim s.m s.b - prim s.m (s.H i) ≤ s.later :=
    Finset.single_le_sum (f := fun j => prim s.m s.b - prim s.m (s.H j))
      (fun j _ => sub_nonneg.mpr (s.activity.rise (s.H_le j))) hi
  linarith

end TerminalDensity.Ranks

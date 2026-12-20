import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A change of slope at a saturated maximum.

A point of a compact testing set has two coordinates, a spatial
exponent and a nonnegative cost. We use the actual upper envelope of
the affine functions. Continuity and attainment are proved below.
-/

noncomputable section

namespace WeightedSpectrum

open Set

def score (c : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - c * p.2

def envelope (S : Set (ℝ × ℝ)) (c : ℝ) : ℝ :=
  sSup (score c '' S)

/-- Geometry of the limit set of separated cells. -/
structure Admissible (S : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact S
  bounds : ∀ p ∈ S, p.1 ≤ 1 ∧ 0 ≤ p.2
  baseline : ∃ d : ℝ, 0 < d ∧ (d, 0) ∈ S

namespace Admissible

variable {S : Set (ℝ × ℝ)} (hS : Admissible S)

include hS

theorem nonempty : S.Nonempty := by
  obtain ⟨d, _, hd⟩ := hS.baseline
  exact ⟨(d,0), hd⟩

theorem score_le {p : ℝ × ℝ} (hp : p ∈ S) (c : ℝ) :
    score c p ≤ envelope S c := by
  have hc : Continuous (score c) :=
    continuous_fst.sub (continuous_const.mul continuous_snd)
  exact le_csSup (hS.compact.bddAbove_image hc.continuousOn) ⟨p, hp, rfl⟩

theorem attain (c : ℝ) : ∃ p ∈ S, score c p = envelope S c := by
  have hc : Continuous (score c) :=
    continuous_fst.sub (continuous_const.mul continuous_snd)
  obtain ⟨p, hp, hm⟩ :=
    hS.compact.exists_isMaxOn hS.nonempty hc.continuousOn
  have hg : IsGreatest (score c '' S) (score c p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hm hq
  exact ⟨p, hp, hg.csSup_eq.symm⟩

theorem positive (c : ℝ) : 0 < envelope S c := by
  obtain ⟨d, hd, hp⟩ := hS.baseline
  have bound := hS.score_le hp c
  simp only [score, mul_zero, sub_zero] at bound
  exact hd.trans_le bound

theorem continuous : Continuous (envelope S) := by
  obtain ⟨r, hr, hmax⟩ :=
    hS.compact.exists_isMaxOn hS.nonempty continuous_snd.continuousOn
  have hr₀ := (hS.bounds _ hr).2
  have diff (c d : ℝ) :
      envelope S c - envelope S d ≤ r.2 * |c - d| := by
    obtain ⟨p, hp, eq⟩ := hS.attain c
    have hp₀ := (hS.bounds _ hp).2
    have hp₁ : p.2 ≤ r.2 := hmax hp
    calc
      envelope S c - envelope S d ≤ score c p - score d p :=
        sub_le_sub eq.ge (hS.score_le hp d)
      _ = p.2 * (d - c) := by unfold score; ring
      _ ≤ p.2 * |c - d| := mul_le_mul_of_nonneg_left (by
        rw [abs_sub_comm]; exact le_abs_self _) hp₀
      _ ≤ r.2 * |c - d| := mul_le_mul_of_nonneg_right hp₁ (abs_nonneg _)
  have hl : LipschitzWith ⟨r.2, hr₀⟩ (envelope S) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    simp only [Real.dist_eq]
    apply abs_sub_le_iff.mpr
    exact ⟨diff c d, by rw [abs_sub_comm c d]; exact diff d c⟩
  exact hl.continuous

end Admissible
end WeightedSpectrum

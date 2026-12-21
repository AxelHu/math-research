import CommonStates.LayerTail

/-!
# Counting positive states from a tail estimate

A bound only for t > R suffices, and we keep the dependence on R.
The strict threshold is one quarter, even with no bound on the
density below the cutoff.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable [MeasurableSingletonClass S]

namespace Experiment

variable (e : Experiment Ω S)

theorem mass_sum_le_one (J : Finset S) : ∑ s ∈ J, e.mass s ≤ 1 := by
  have hd : (J : Set S).PairwiseDisjoint e.cell := by
    intro s _ t _ hst
    exact e.cell_disjoint hst
  have hu := measureReal_biUnion_finset (μ := e.p) hd (fun s _ => e.measurable_cell s)
  simp_rw [mass_cell_p] at hu
  rw [← hu]
  exact measureReal_le_one

theorem count_of_bound {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (h : ∀ s ∈ e.positive, b ≤ a * e.mass s) :
    e.positive.Finite ∧ (e.positive.ncard : ℝ) * b ≤ a := by
  have hJ (J : Finset S) (hsub : (J : Set S) ⊆ e.positive) :
      (J.card : ℝ) * b ≤ a := by
    calc
      _ = ∑ _s ∈ J, b := by simp
      _ ≤ ∑ s ∈ J, a * e.mass s := Finset.sum_le_sum fun s hs => h s (hsub hs)
      _ = a * ∑ s ∈ J, e.mass s := (Finset.mul_sum _ _ _).symm
      _ ≤ a := mul_le_of_le_one_right ha (e.mass_sum_le_one J)
  have hf : e.positive.Finite := by
    by_contra hnf
    obtain ⟨J, hsub, hc⟩ := (show e.positive.Infinite from hnf).exists_subset_card_eq
      (⌊a / b⌋₊ + 1)
    have hl := Nat.le_floor ((le_div_iff₀ hb).mpr (hJ J hsub))
    rw [hc] at hl
    exact Nat.not_succ_le_self _ hl
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hJ _ (le_of_eq hf.coe_toFinset)

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e)

theorem tail_state_estimate {C R : ℝ} (hR : 0 < R)
    (ht : ∀ t > R, t ^ 2 * e.q.real {x | t < d.h x} ≤ C) (s : S) :
    e.mass s ≤ R * e.mass s ^ 2 + C / R := by
  have hi := integral_le_cutoff_of_tail d.integrable d.nonneg (e.cell s) hR ht
  rwa [d.cell_integral, e.mass_cell_q] at hi

theorem tail_state_min {C R : ℝ} (hC : C < 1 / 4) (hR : 0 < R)
    (ht : ∀ t > R, t ^ 2 * e.q.real {x | t < d.h x} ≤ C)
    (s : S) (hs : 0 < e.mass s) :
    1 + Real.sqrt (1 - 4 * C) ≤ 2 * R * e.mass s := by
  have hlarge : 1 < 2 * R * e.mass s := by
    by_contra! h
    have hcut : R ≤ 1 / (2 * e.mass s) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hb := d.tail_state_estimate (show 0 < 1 / (2 * e.mass s) by positivity)
      (fun t htt => ht t (hcut.trans_lt htt)) s
    field_simp at hb
    nlinarith [mul_lt_mul_of_pos_right hC hs]
  have h2 := d.tail_state_estimate hR ht s
  have hmul : e.mass s * R ≤ (R * e.mass s ^ 2) * R + C := by
    simpa only [add_mul, div_mul_cancel₀ _ hR.ne'] using mul_le_mul_of_nonneg_right h2 hR.le
  rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

theorem count_of_tail {C R : ℝ} (hC : C < 1 / 4) (hR : 0 < R)
    (ht : ∀ t > R, t ^ 2 * e.q.real {x | t < d.h x} ≤ C) :
    e.positive.Finite ∧
      (e.positive.ncard : ℝ) * (1 + Real.sqrt (1 - 4 * C)) ≤ 2 * R :=
  e.count_of_bound (by positivity) (by positivity) (fun s hs => d.tail_state_min hC hR ht s hs)

theorem finite_of_eventual_tail {C : ℝ} (hC : C < 1 / 4)
    (ht : ∀ᶠ t : ℝ in atTop, t ^ 2 * e.q.real {x | t < d.h x} ≤ C) :
    e.positive.Finite := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 ht
  exact (d.count_of_tail hC (show 0 < max 1 R by positivity)
    (fun t htt => hR t ((le_max_right 1 R).trans htt.le))).1

theorem frequent_large_tail (hs : e.positive.Infinite) {C : ℝ} (hC : C < 1 / 4) :
    ∃ᶠ t : ℝ in atTop, C < t ^ 2 * e.q.real {x | t < d.h x} := by
  by_contra h
  have hle : ∀ᶠ t : ℝ in atTop, t ^ 2 * e.q.real {x | t < d.h x} ≤ C := by
    simpa only [not_lt] using not_frequently.mp h
  exact hs (d.finite_of_eventual_tail hC hle)

end Density

end CommonStates

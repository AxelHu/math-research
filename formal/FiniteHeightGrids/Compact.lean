import FiniteHeightGrids.Strict
import FiniteHeightGrids.Closed

/-!
Work in a fixed matrix of effective coefficients. An upper cut on all
assignments puts the matrix in the unit box. Intersecting with the
closed set of log-factorable matrices preserves compactness.
-/

noncomputable section
namespace FiniteHeightGrids

open Set

variable {R I J : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {p q : ℝ} {a : R → I → ℝ}

theorem unit_box (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i) (hc : bounded q 1 a) :
    a ∈ Icc (0 : R → I → ℝ) 1 := by
  refine ⟨ha,?_⟩
  intro r i
  let s : R → I := fun _ => i
  have hs := assign_nonneg ha s
  have h : assign a s i ^ q ≤ 1 := by
    have hu := Finset.single_le_sum
      (f := fun j => (1:ℝ) * assign a s j ^ q)
      (fun j _ => mul_nonneg zero_le_one (Real.rpow_nonneg (hs j) _)) (Finset.mem_univ i)
    simpa only [one_mul] using hu.trans (hc s)
  have hsum : assign a s i ≤ 1 := (Real.rpow_le_rpow_iff (hs i) zero_le_one
    (zero_lt_one.trans hq)).mp (by rw [Real.one_rpow]; exact h)
  simp only [assign,take,s,if_true] at hsum
  exact (Finset.single_le_sum (f := fun u => a u i) (fun u _ => ha u i)
    (Finset.mem_univ r)).trans hsum

theorem expense_continuous (hq : 1 < q) (s : R → I) :
    Continuous (fun a : R → I → ℝ => expense q (assign a s)) := by
  unfold expense moment
  refine continuous_finset_sum _ fun i _ => continuous_const.mul
    (Continuous.rpow_const ?_ (fun _ => Or.inr (zero_lt_one.trans hq).le))
  unfold assign
  refine continuous_finset_sum _ fun r _ => ?_
  unfold take
  by_cases he : s r = i
  · simp only [he,if_true]
    exact (continuous_apply i).comp (continuous_apply r)
  · simp only [he,if_false]
    exact continuous_const

omit [DecidableEq I] in
theorem objective_continuous (hp : 1 < p) (w : I → ℝ) :
    Continuous (fun a : R → I → ℝ => objective p w a) := by
  have hp0 := zero_lt_one.trans hp
  unfold objective root
  refine continuous_finset_sum _ fun r _ => Continuous.rpow_const ?_
    (fun _ => Or.inr (inv_pos.mpr hp0).le)
  unfold moment
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    (((continuous_apply i).comp (continuous_apply r)).rpow_const (fun _ => Or.inr hp0.le))

def body (q : ℝ) (slot : R → I → J) :=
  (Icc (0 : R → I → ℝ) 1 ∩ logFactors slot) ∩ {a | bounded q 1 a}

theorem body_compact (hq : 1 < q) (slot : R → I → J) :
    IsCompact (body q slot) := by
  refine (isCompact_Icc.inter_right (factors_closed slot)).inter_right ?_
  simp only [bounded,Set.setOf_forall]
  exact isClosed_iInter fun s => isClosed_le (expense_continuous hq s) continuous_const

theorem body_max (hp : 1 < p) (hq : 1 < q) (w : I → ℝ) (slot : R → I → J)
    (hne : (body q slot).Nonempty) :
    ∃ a ∈ body q slot, ∀ b ∈ body q slot, objective p w b ≤ objective p w a := by
  obtain ⟨a,ha,hh⟩ := (body_compact hq slot).exists_isMaxOn hne
    (objective_continuous hp w).continuousOn
  exact ⟨a,ha,fun _ hb => hh hb⟩

end FiniteHeightGrids

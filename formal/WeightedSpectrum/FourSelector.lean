import WeightedSpectrum.FourDual
import Mathlib.Topology.Order.IntermediateValue

/-! One scalar intermediate-value argument chooses a supporting
slope. No minimax theorem or differentiability at zero mass is used. -/

noncomputable section
namespace WeightedSpectrum.Four.Dual
open Finset
open Affine (shannon duration shannon_continuous duration_continuous)

def tilted (T : Finset Label) (p : Label → ℝ) (s x : ℝ) (g : Label) :=
  weight p s x g / partition T p s x

variable {T : Finset Label} (ht : T.Nonempty) (p : Label → ℝ) (s : ℝ)
include ht

theorem tilted_pos (x : ℝ) (g : Label) : 0 < tilted T p s x g :=
  div_pos (weight_pos _ _ _ _) (partition_pos ht _ _ _)

theorem tilted_sum (x : ℝ) : ∑ g ∈ T, tilted T p s x g = 1 := by
  simp only [tilted, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (partition_pos ht p s x).ne'

theorem identity {x : ℝ} (hx : 0 ≤ x) :
    balance T p (tilted T p s x) s x =
      (x+1/16) * Real.log (partition T p s x) := by
  rw [expansion _ _ _ _ hx]
  congr 1
  have hlog (g : Label) : Real.log (weight p s x g) - Real.log (tilted T p s x g) =
      Real.log (partition T p s x) := by
    rw [tilted, Real.log_div (weight_pos _ _ _ _).ne' (partition_pos ht _ _ _).ne']
    ring
  simp only [hlog, ← sum_mul, tilted_sum ht, one_mul]

omit ht in
theorem continuous_weight (g : Label) :
    ContinuousOn (fun x => weight p s x g) (Set.Icc (0:ℝ) 1) := by
  unfold weight
  refine ContinuousOn.rexp (ContinuousOn.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro x hx
    have h0 := hx.1
    exact ne_of_gt (by positivity)

theorem continuous_tilted :
    ContinuousOn (tilted T p s) (Set.Icc (0:ℝ) 1) := by
  refine continuousOn_pi.mpr fun g => ?_
  exact (continuous_weight p s g).div
    (continuousOn_finset_sum _ (fun j _ => continuous_weight p s j))
    (fun x _ => (partition_pos ht p s x).ne')

theorem supporting :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      supports x (shannon T (tilted T p s x)) (duration T (tilted T p s x)) := by
  let u := tilted T p s
  by_cases h0 : duration T (u 0) ≤ shannon T (u 0)
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,Or.inl ⟨rfl,h0⟩⟩
  by_cases h1 : shannon T (u 1) ≤ duration T (u 1)
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl ⟨rfl,h1⟩)⟩
  let f := fun x => shannon T (u x) - duration T (u x)
  have hf : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    ((shannon_continuous T).comp_continuousOn (continuous_tilted ht p s)).sub
      ((duration_continuous T).comp_continuousOn (continuous_tilted ht p s))
  have hm : 0 ∈ Set.Icc (f 0) (f 1) :=
    ⟨sub_nonpos.mpr (le_of_not_ge h0),sub_nonneg.mpr (le_of_not_ge h1)⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc zero_le_one hf hm
  exact ⟨x,hx,Or.inr (Or.inr (sub_eq_zero.mp h))⟩

end WeightedSpectrum.Four.Dual

module

public import OrderedFaces.Reference

@[expose] public section

/-!
# The circuit criterion for arbitrary probability laws

One fixed exponent works simultaneously over every input law and
every phase if and only if a power bound holds separately at the
uniform law on each circuit. Distinct atoms may give the same tuple.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

open Transfer Fibers

variable {X J D : Type} [Fintype X] [Fintype J] (L : J → X → D)

def Unrestricted : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle),
      (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
      joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ c

variable [DecidableEq X] (S : Finset (Face X))

theorem reference_necessary (h : Unrestricted L) : References L S := by
  obtain ⟨c, hc, hu, hb⟩ := h
  refine fun A _ => ⟨c, hc, hu, ?_⟩
  intro I _ _ q
  have hh := (hb I (fun _ => flat A) q).2
  rw [rpow_product _ _ _ (fun i => value_nonneg _ _ _)] at hh
  exact hh

variable [DecidableEq D] [Fintype D] [Nonempty J]

theorem finite_criterion (hc : Covers L S) : Unrestricted L ↔ References L S := by
  classical
  refine ⟨reference_necessary L S, fun h => ?_⟩
  obtain ⟨R, hr, hd⟩ := gaps L S hc
  obtain ⟨T, ht, hb⟩ := profiles L S h
  let K := 1 + costFactor L * (R*T)
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (mul_nonneg (costFactor_nonneg L) (mul_nonneg hr ht))
  have hk := zero_lt_one.trans_le hK
  refine ⟨1/K, one_div_pos.mpr hk, div_le_one_of_le₀ hK hk.le, ?_⟩
  intro I _ _ μ q
  refine ⟨lower L μ q, ?_⟩
  by_cases hz : 0 < joint L μ q
  · have hg : ∑ i, (1 - value L (μ i) (q i)) ≤ R*T * loss (joint L μ q) := by
      have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (μ i) (q i))
      rw [← Finset.mul_sum] at he
      rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_left (hb I μ q hz) hr)
    obtain ⟨hp, hl⟩ := loss_transfer
      (fun i => Fibers.nonneg L (μ i) (q i)) (fun _ => le_one _ _ _)
      (fun _ => value_le_mass _ _ _) (fun _ => value_nonneg _ _ _)
      (fun _ => count_bound _ _ _) hz (joint_upper L μ q) hg
    rw [← Real.log_le_log_iff hz (Real.rpow_pos_of_pos hp _), Real.log_rpow hp]
    rw [one_div, le_inv_mul_iff₀ hk]
    unfold loss at hl
    rw [mul_neg] at hl
    exact neg_le_neg_iff.mp hl
  exact (le_of_not_gt hz).trans (Real.rpow_nonneg
    (Finset.prod_nonneg fun _ _ => value_nonneg _ _ _) _)

end OrderedPhases.Power.Faces

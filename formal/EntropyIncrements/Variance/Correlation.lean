import EntropyIncrements.Variance.Power

/-!
# Optimal variance coefficient of one factor

The variance ratio is tested only on bounded functions of positive
variance. We insert zero into the set of ratios to cover a constant sum.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

namespace Factor
universe u v
variable {G : Type v} (F : Factor.{u} G)
variable [AddCommGroup G]

def ratios : Set ℝ :=
  insert 0 {r | ∃ f : G → ℝ, Bounded f ∧ 0 < F.spread f ∧ r = F.gain f / F.spread f}

def coeff := sSup F.ratios

def maximalCorrelation := √F.coeff

theorem ratios_le_one : ∀ r ∈ F.ratios, r ≤ 1 := by
  intro r hr
  rcases hr with rfl | ⟨f,hf,hp,rfl⟩
  · exact zero_le_one
  · exact (div_le_one hp).mpr (F.gain_bounds hf).2

theorem coeff_nonneg : 0 ≤ F.coeff := le_csSup ⟨_,F.ratios_le_one⟩ (Set.mem_insert _ _)

theorem coeff_le : F.coeff ≤ 1 :=
  csSup_le ⟨_, Set.mem_insert _ _⟩ F.ratios_le_one

theorem coeff_test (f : G → ℝ) (hf : Bounded f) :
    F.gain f ≤ F.coeff * F.spread f := by
  have hg := F.gain_bounds hf
  rcases (hg.1.trans hg.2).eq_or_lt with h | h
  · rw [← h,mul_zero]
    exact hg.2.trans_eq h.symm
  · refine (div_le_iff₀ h).mp ?_
    exact le_csSup ⟨_, F.ratios_le_one⟩ (Set.mem_insert_of_mem _
      (show F.gain f / F.spread f ∈ {r | ∃ g : G → ℝ,
        Bounded g ∧ 0 < F.spread g ∧ r = F.gain g / F.spread g} from ⟨f,hf,h,rfl⟩))

theorem coeff_min {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : G → ℝ, Bounded f → F.gain f ≤ c * F.spread f) : F.coeff ≤ c := by
  apply csSup_le ⟨_, Set.mem_insert _ _⟩
  rintro r (rfl | ⟨f,hf,hp,rfl⟩)
  · exact hc
  · exact (div_le_iff₀ hp).mpr (h f hf)

theorem coeff_admits {w : ℝ} (hw : 0 ≤ w) (h : w * F.coeff ≤ 1) :
    Criterion (fun _ : Unit => F) () (fun _ => w) where
  weights _ := hw
  common _ _ _ := rfl
  bound f hf := by
    rw [Fintype.sum_unique]
    have hg := F.gain_bounds hf
    calc
      _ ≤ w * (F.coeff * F.spread f) := mul_le_mul_of_nonneg_left (F.coeff_test f hf) hw
      _ ≤ F.spread f := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (hg.1.trans hg.2) h

theorem maximalCorrelation_squares : F.maximalCorrelation ^ 2 = F.coeff :=
  sq_sqrt F.coeff_nonneg

theorem maximalCorrelation_le : F.maximalCorrelation ≤ 1 :=
  Real.sqrt_le_one.mpr F.coeff_le

variable [IsAddTorsionFree G]

theorem entropy_order : F.L ≤ F.H := by
  obtain ⟨A,_⟩ := (F.coeff_admits zero_le_one (by simpa using F.coeff_le)).realization.2
  exact A.part_le ()

theorem coeff_pos (hl : 0 < F.L) : 0 < F.coeff := by
  by_contra! he
  have hz := le_antisymm he F.coeff_nonneg
  have hp : 0 < (exp F.L-1)^2 := pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr hl)) 2
  let u := ((exp F.H-1)^2+1)/(exp F.L-1)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have h := (F.coeff_admits hu (by rw [hz,mul_zero]; norm_num)).power
  rw [Fintype.sum_unique] at h
  unfold u at h
  rw [div_mul_cancel₀ _ hp.ne'] at h
  linarith

theorem coeff_power (hl : 0 < F.L) :
    (exp F.L-1)^2 ≤ F.coeff * (exp F.H-1)^2 := by
  have hp := F.coeff_pos hl
  have h := (F.coeff_admits (inv_pos.mpr hp).le (inv_mul_cancel₀ hp.ne').le).power
  rw [Fintype.sum_unique, inv_mul_le_iff₀ hp] at h
  exact h

theorem coeff_strict (hl : 0 < F.L) (ht : ¬F.terminal) :
    (exp F.L-1)^2 < F.coeff * (exp F.H-1)^2 := by
  have hp := F.coeff_pos hl
  have h := (F.coeff_admits (inv_pos.mpr hp).le (inv_mul_cancel₀ hp.ne').le).strict
    () (inv_pos.mpr hp) hl ht
  rw [Fintype.sum_unique, inv_mul_lt_iff₀ hp] at h
  exact h

end Factor

end EntropyIncrements.Gauss.Factors

import PeakCoeff.Digits.OptimalOrbit
import PeakCoeff.Digits.DigitWaves

/-! Summing the one-step inequality gives an exact finite-time
identity, with a bounded boundary term and a nonnegative defect. -/

noncomputable section
namespace PeakDigits
open Real Finset

def pathSum (s m : ℕ) (δ : ℝ) (N : ℕ) :=
  angularSum s (-(m*angle s)+δ) N

def pathCost (s m : ℕ) (δ : ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ range N, cost s δ (principal (orbit s m n x)) (principal (orbit s m (n+1) x))

def target (s : ℕ) (δ : ℝ) := 2*cos (contact s)*cos δ

theorem telescoping (s m : ℕ) (δ : ℝ) (N : ℕ) (x : ℝ) :
    pathSum s m δ N x + 2*pathCost s m δ N x =
      N*target s δ + 2*(correction s δ (principal (orbit s m N x))
        - correction s δ (principal (orbit s m 0 x))) := by
  unfold pathSum angularSum pathCost target
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,cost,principal_cos]
    rw [show (s:ℝ)^n*x+(-(m*angle s)+δ)=orbit s m n x + δ by unfold orbit; ring]
    push_cast
    linear_combination ih

variable {s m : ℕ} {δ : ℝ} (hs : 3≤s) (hm : Odd m) (hd : Certified s δ)
include hs hm hd

theorem each_cost (n : ℕ) (x : ℝ) :
    0≤cost s δ (principal (orbit s m n x)) (principal (orbit s m (n+1) x)) :=
  (cost_bound hs hd (principal_mem _) (principal_mem _) (principal_odd hs hm n x)).1

theorem pathCost_nonneg (N : ℕ) (x : ℝ) : 0≤pathCost s m δ N x :=
  sum_nonneg (fun n _ => each_cost hs hm hd n x)

theorem pathCost_zero {N : ℕ} (hN : 0<N) (x : ℝ) :
    pathCost s m δ N x=0 ↔ |principal (orbit s m 0 x)|=contact s := by
  constructor
  · intro h
    have h₀ := (sum_eq_zero_iff_of_nonneg (fun n _ => each_cost hs hm hd n x)).1 h
      0 (mem_range.mpr hN)
    exact ((cost_bound hs hd (principal_mem _) (principal_mem _)
      (principal_odd hs hm 0 x)).2 h₀).1
  · intro h
    have he (n : ℕ) : |principal (orbit s m n x)|=contact s := by
      induction n with
      | zero => exact h
      | succ n ih => rw [next_angle hs,flip_contact hs hm ih,abs_neg,ih]
    apply sum_eq_zero
    intro n _
    rw [next_angle hs,flip_contact hs hm (he n),cost_contact hs δ (he n)]

theorem periodic_optimum {N : ℕ} (hN : 0<N) {x : ℝ}
    (hp : principal (orbit s m N x) = principal (orbit s m 0 x)) :
    pathSum s m δ N x ≤ N*target s δ ∧
    (pathSum s m δ N x = N*target s δ ↔ |principal (orbit s m 0 x)|=contact s) := by
  have ht := telescoping s m δ N x
  rw [hp,sub_self,mul_zero,add_zero] at ht
  refine ⟨by linarith only [ht,pathCost_nonneg hs hm hd N x],?_⟩
  rw [←pathCost_zero hs hm hd hN]
  constructor <;> intro h <;> linarith only [ht,h]

theorem path_bounds : ∃ B : ℝ,0≤B ∧ ∀ N : ℕ,
    (∀ x : ℝ,pathSum s m δ N x≤ N*target s δ+B) ∧
    (∃ x : ℝ,N*target s δ-B≤ pathSum s m δ N x) := by
  obtain ⟨C,hC,hb⟩ := correction_bound s δ
  obtain ⟨x,hx⟩ := optimal_orbit hs hm δ
  have h (n : ℕ) (y : ℝ) := abs_le.mp (hb _ (principal_mem (orbit s m n y)))
  refine ⟨4*C,by positivity,fun N => ⟨fun y => ?_,x,?_⟩⟩
  · linarith only [telescoping s m δ N y,(h N y).2,(h 0 y).1,pathCost_nonneg hs hm hd N y]
  · have he : pathCost s m δ N x = 0 := sum_eq_zero (fun n _ => hx n)
    linarith only [telescoping s m δ N x,(h N x).1,(h 0 x).2,he]

end PeakDigits

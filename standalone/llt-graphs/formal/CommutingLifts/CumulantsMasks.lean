module
public import CommutingLifts.CumulantsStable
public import CommutingLifts.CumulantsMacdonaldCumulant

/-!
# An exact descent-set decomposition on the polynomial level
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Alternant Finset Polynomial ColorTable Restrictions
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T : Type*} [LinearOrder T] [Fintype T] {h : T → ℕ} {s n : ℕ}
    (c : T → Clr s)

theorem per_word (u : Box h → Fin n) :
    (∑ m : Mask h, (X : QT)^(major m) * C ((m.setup c).weighted u)) =
      ∑ π : Part s, Series.mu π • weight c π u := by
  rw [sum_eq_single_of_mem (desc u) (mem_univ _)]
  · unfold Grid.Setting.weighted
    rw [map_sum,Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    unfold Grid.Setting.value
    rw [map_zsmul,mul_smul_comm,ite_eq_left (((desc u).valid _).mpr rfl)]
    have he : ((desc u).setup c).total π u = score c π u (desc u) := by
      refine sum_congr rfl fun t _ => ?_
      simp only [Mask.setup,Mask.attacks]
    rw [he,weight,mon,mul_comm]
  · intro m _ hm
    have hn : ¬ m.skew.grid.Valid u := mt (m.valid u).mp (Ne.symm hm)
    simp only [Grid.Setting.weighted, Grid.Setting.value, ite_eq_right hn,
      smul_zero,sum_const_zero,map_zero,mul_zero]

def mark (m : Mask h) (F : MvPolynomial (Fin n) ℤ[X]) :=
  MvPolynomial.C ((X : QT)^major m) * MvPolynomial.map C F

omit [LinearOrder T] in
theorem sum_mark {V : Type*} [Fintype V] (w : Mask h → (V → Fin n) → ℤ[X]) :
    (∑ m : Mask h, mark m (enumerate (w m))) =
    enumerate (fun u => ∑ m, (X : QT)^major m * C (w m u)) := by
  simp only [mark,enumerate,map_sum,Finset.mul_sum,
    MvPolynomial.map_monomial,MvPolynomial.C_mul_monomial]
  exact sum_comm

theorem raw_box (m : Mask h) (n : ℕ) :
    (m.setup c).rawLLT n = enumerate (fun u : Box h → Fin n => (m.setup c).weighted u) := by
  rw [Grid.Setting.raw_eq]
  rfl

theorem numerator_sum (h : T → ℕ) (n : ℕ) :
    numerator c h n = ∑ m : Mask h, mark m ((m.setup c).rawLLT n) := by
  simp_rw [raw_box, numerator_eq]
  rw [sum_mark (fun (m : Mask h) (u : Box h → Fin n) => (m.setup c).weighted u)]
  exact congrArg enumerate (funext fun u => (per_word c u).symm)

end Ribbon

end Cumulants

end
end CommutingLifts

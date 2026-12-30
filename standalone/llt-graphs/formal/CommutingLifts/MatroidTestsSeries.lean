module
public import CommutingLifts.MatroidTestsEuler
public import CommutingLifts.CumulantsClearing

/-!
# Canceling the normalization on formal series without boundedness assumptions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Chains

namespace Flats

variable {s d : ℕ} {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P]
    (F : Flats s d P)

open Series Polynomial

theorem step_inj : Function.Injective step := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext k
  induction k with
  | zero =>
    have h : 0 - f 0 = 0 := congrFun hf 0
    simpa using h
  | succ k ih =>
    have h : f k - f (k+1) = 0 := congrFun hf (k+1)
    exact (sub_eq_zero.mp h).symm.trans ih

theorem clear_inj (d : ℕ) : Function.Injective (clear d) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih => exact ih.comp step_inj

variable {I : Type*} [Fintype I] (w : Part s → I → ℕ)

def numerator : ℤ[X] := F.mobius (fun a => ∑ i, X^(w a i))

def series : Seq := (-1 : ℤ)^d • F.mobius (fun a => ∑ i, count d (w a i))

theorem series_eq (j : ℕ) : F.series w j = F.coefficient w j := by
  simp only [series, mobius, coefficient, value, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]

theorem clear_series : clear d (F.series w) = Series.coeffs (F.numerator w) := by
  rw [series,map_smul,numerator]
  rw [show clear d (F.mobius (fun a => ∑ i, count d (w a i))) =
    F.mobius (fun a => clear d (∑ i, count d (w a i))) from
    F.map_mobius (clear d).toAddMonoidHom _]
  rw [show Series.coeffs (F.mobius (fun a => ∑ i, X^(w a i))) =
    F.mobius (fun a => Series.coeffs (∑ i, X^(w a i))) from
    F.map_mobius Series.coeffs.toAddMonoidHom _]
  rw [mobius,mobius,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm,Finset.smul_sum]
  apply congrArg
  apply sum_congr rfl
  intro l _
  rw [map_sum,map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  rw [clear_monomial,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem read_coefficient {p : ℤ[X]} (he : (X-1)^d * p = F.numerator w) (j : ℕ) :
    p.coeff j = F.coefficient w j := by
  have hi : Series.coeffs p = F.series w := by
    apply clear_inj d
    rw [← polynomial, he, F.clear_series]
  exact (congrFun hi j).trans (F.series_eq w j)

end Flats

end MatroidTests

end
end CommutingLifts

module
public import CommutingLifts.CumulantsWeight

/-!
# Degree preservation on normalized restrictions before specialization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace PairTable.Data.Rows
open Restrictions Degree Matrix MvPolynomial
open scoped Classical

variable {V K I J : Type*} [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {s : ℕ} [LinearOrder I] [Fintype I] [Fintype J]
    {D : Data (MvPolynomial V K) s I J} (R : D.Rows)

theorem independent (a : Part s) : Function.Injective (R.L a).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [Matrix.det_of_isLowerTriangular _ (R.lower a)]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => R.display.nonzero a i)

theorem step_degree (hz : ∀ e, (D.z e).IsHomogeneous 1)
    (hg : ∀ a, Graded (D.mass a D.shift) (D.weight a) (R.L a))
    (b a : Part s) (h : a ≤ b) (i j : I) :
    slice (D.weight a i) (D.weight b j) (R.display.step b a h i j) =
      R.display.step b a h i j := by
  let M := D.diff b a D.shift • R.L a
  let U := R.display.step b a h
  have he : R.L b = M * U := by
    unfold M
    rw [Matrix.smul_mul]
    exact R.display.spec b a h
  have hinj : Function.Injective M.mulVec := by
    intro x y hxy
    apply R.independent a
    unfold M at hxy
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at hxy
    funext k
    exact mul_left_cancel₀ (D.diff_ne b a D.shift) (congrFun hxy k)
  have hg' : Graded (D.mass b D.shift) (D.weight a) M := by
    intro k l
    unfold M
    rw [Matrix.smul_apply,smul_eq_mul,← D.reconcile b a h,add_assoc]
    exact (D.diff_degree hz b a).mul (hg a k l)
  refine coordinates hg' hinj (n := D.weight b j) (x := fun k => U k j) ?_ i
  intro k
  have hh := hg b k j
  rw [he] at hh
  exact hh
end PairTable.Data.Rows

namespace Restrictions.System
open Degree
variable {K I : Type*} [CommRing K] {s : ℕ} [LinearOrder I] [Fintype I]

def Graded (F : System K s I) (w : Part s → I → ℕ) : Prop :=
  ∀ b a h i j, slice (w a i) (w b j) (F.T b a h i j) = F.T b a h i j

end Restrictions.System

end Cumulants

end
end CommutingLifts

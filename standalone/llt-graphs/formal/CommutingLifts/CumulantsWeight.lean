module
public import CommutingLifts.CumulantsUniform

/-!
# Extracting graded coordinates and accounting for all normalization shifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Degree
open Finset MvPolynomial
open scoped Classical

variable {V W K I : Type*} [CommRing K]

open Matrix

theorem offset (m a b : ℕ) :
    slice (K := K) (V := V) (m+a) (m+b) = slice a b := by
  simp [slice, show m+b-(m+a) = b-a by omega]

variable [Fintype I] {J : Type*}

def Graded (u : ℕ) (a : I → ℕ) (M : Matrix J I (MvPolynomial V K)) :=
  ∀ i j, (M i j).IsHomogeneous (u + a j)

theorem take_sum {u : ℕ} {a : I → ℕ} {M : Matrix J I (MvPolynomial V K)}
    (h : Graded u a M) (n : ℕ) (x : I → MvPolynomial V K) (j : J) :
    slice 0 (u+n) ((M *ᵥ x) j) =
      (M *ᵥ (fun i => slice (a i) n (x i))) j := by
  rw [mulVec,dotProduct,map_sum,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [times (h j i),zero_add,offset]

theorem coordinates {u : ℕ} {a : I → ℕ} {M : Matrix J I (MvPolynomial V K)}
    (h : Graded u a M) (hinj : Function.Injective M.mulVec)
    {n : ℕ} {x : I → MvPolynomial V K}
    (hx : ∀ j, ((M *ᵥ x) j).IsHomogeneous (u+n)) (i : I) :
    slice (a i) n (x i) = x i := by
  have he : (fun k => slice (a k) n (x k)) = x := by
    apply hinj
    funext j
    rw [← take_sum h,at_zero,homogeneousComponent_eq_self (hx j)]
  exact congrFun he i

theorem preserve {J : Type*} {a : J → ℕ} {b : I → ℕ}
    {M : Matrix J I (MvPolynomial V K)}
    (h : ∀ i j, slice (a i) (b j) (M i j) = M i j)
    (n : ℕ) (x : I → MvPolynomial V K) (i : J) :
    slice (a i) n ((M *ᵥ x) i) = (M *ᵥ (fun j => slice (b j) n (x j))) i := by
  rw [mulVec,dotProduct,map_sum,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => move (h i j) n _

end Degree

namespace PairTable.Data
open Restrictions Degree Matrix MvPolynomial
open scoped Classical
variable {V K I J : Type*} [CommRing K] {s : ℕ} [LinearOrder I] [Fintype I] [Fintype J]
  (D : Data (MvPolynomial V K) s I J)

def mass (b : Part s) (v : J → ℕ) := ∑ j, D.kept b j (v j)
def drop (b a : Part s) := ∑ j, D.lost b a j (D.shift j)
def weight (b : Part s) (i : I) := D.mass b (D.extra i)

theorem shifted (b : Part s) (i : I) :
    D.mass b (D.inv i) = D.mass b D.shift + D.weight b i := by
  unfold weight mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b (D.left j) (D.right j)
  · simp [kept,h,extra,Nat.add_sub_of_le (D.small i j)]
  · simp [kept,h]

theorem reconcile (b a : Part s) (h : a ≤ b) :
    D.drop b a + D.mass a D.shift = D.mass b D.shift := by
  unfold drop mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : a (D.left j) (D.right j)
  · simp [lost,Split,kept,ha,show b (D.left j) (D.right j) from h ha]
  · simp [lost,Split,kept,ha]

variable (hz : ∀ j, (D.z j).IsHomogeneous 1)

include hz in
theorem mass_degree (b : Part s) (v : J → ℕ) :
    (D.total b v).IsHomogeneous (D.mass b v) := by
  apply IsHomogeneous.prod
  intro j _
  simpa only [one_mul] using (hz j).pow (D.kept b j (v j))

include hz in
theorem diff_degree (b a : Part s) :
    (D.diff b a D.shift).IsHomogeneous (D.drop b a) := by
  apply IsHomogeneous.prod
  intro j _
  simpa only [one_mul] using (hz j).pow (D.lost b a j (D.shift j))

end PairTable.Data

end Cumulants

end
end CommutingLifts

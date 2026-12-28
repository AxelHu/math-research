module
public import CommutingLifts.ModularDefectTriangle
public import CommutingLifts.ModularDefectWeighted

/-!
# A common fiber and its compatible frames for the three weighted word sums
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [Field K]
    (A : Stock V L)

variable [Fintype V] {a b j : V} {W : Board V}

def point (K : Type*) [Field K] (a b j i : V) : K :=
  ((Fintype.equivFin V (if i = a ∨ i = b then j else i)).val : K)

theorem point_x (K : Type*) [Field K] (a b j : V) :
    eval (point K a b j) (root K b j) = 0 := by
  simp [root,point]

theorem point_y (K : Type*) [Field K] (a b j : V) :
    eval (point K a b j) (root K a j) = 0 := by
  simp [root,point]

theorem Triangle.nonzero (T : Triangle W a b j) [CharZero K] :
    eval (point K a b j) (correcting K W a b) ≠ 0 := by
  rw [correcting,map_prod]
  refine prod_ne_zero_iff.mpr ?_
  rintro ⟨i,l⟩ _
  split
  · rename_i h
    have hi : i < l := h.1
    have hn := h.2
    have hl := T.left
    have hr := T.right
    rw [map_pow,root,map_sub,eval_X,eval_X]
    by_cases he : point K a b j l = point K a b j i
    · have u : (if l = a ∨ l = b then j else l) =
          (if i = a ∨ i = b then j else i) :=
        (Fintype.equivFin V).injective (Fin.ext (Nat.cast_injective (R := K) he))
      have e : W i l = 0 := by
        have := T.first
        have := T.last
        split_ifs at u <;> grind
      rw [e,pow_zero]
      exact one_ne_zero
    exact pow_ne_zero _ (sub_ne_zero.mpr he)
  · rw [map_one]
    exact one_ne_zero

def middle (W : Board V) (b j : V) := W.addEdge b j
def endBoard (W : Board V) (a b j : V) := (W.middle b j).addEdge a j

structure Trial (K : Type*) [Field K] (W : Board V) (a b j : V) where
  tri : W.Triangle a b j
  first : W.Realization K
  mid : (W.middle b j).Realization K
  last : (W.endBoard a b j).Realization K

variable [Fintype L]

namespace Trial

variable (S : Trial K W a b j)

def F := W.chooseFrame A S.first
def G := (W.middle b j).chooseFrame A S.mid
def H := (W.endBoard a b j).chooseFrame A S.last

omit [Fintype V] [LinearOrder L] [Fintype L] in
theorem m_eq (T : W.Triangle a b j) :
    (W.middle b j).spl A K = W.spl A K ⊓ pair A K b j 1 :=
  W.extra A T.right T.first

omit [Fintype V] [LinearOrder L] [Fintype L] in
theorem h_eq (T : W.Triangle a b j) :
    (W.endBoard a b j).spl A K = (W.middle b j).spl A K ⊓ pair A K a j 1 := by
  exact (W.middle b j).extra A (T.left.trans T.right) (by
    simp [middle,addEdge,T.left.ne,T.last])

def B : (S.F A).Between (S.G A) (root K b j) :=
  (S.F A).between (S.G A) (root_degree _ _) (by rw [m_eq A S.tri]; exact inf_le_left)
    fun v hv => by
      rw [m_eq A S.tri]
      exact ⟨(W.spl A K).smul_mem _ hv,enforce A b j _⟩

def D : (S.G A).Between (S.H A) (root K a j) :=
  (S.G A).between (S.H A) (root_degree _ _) (by rw [h_eq A S.tri]; exact inf_le_left)
    fun v hv => by
      rw [h_eq A S.tri]
      exact ⟨((W.middle b j).spl A K).smul_mem _ hv,enforce A a j _⟩

def firstStep : Step K (W.deg A) ((W.middle b j).deg A) :=
  (S.B A).step (point_x K a b j) (t := j)
    (by rw [root,map_sub,pderiv_X_self,pderiv_X_of_ne S.tri.right.ne,sub_zero])

def lastStep : Step K ((W.middle b j).deg A) ((W.endBoard a b j).deg A) :=
  (S.D A).step (point_y K a b j) (t := j)
    (by rw [root,map_sub,pderiv_X_self,pderiv_X_of_ne (S.tri.left.trans S.tri.right).ne,
      sub_zero])

end Trial

end Board

end ModularDefect

end
end CommutingLifts

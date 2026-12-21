import CircleLists.Ordered.Diagonal

/-! Products before and after omitting every angular multiplier common to a pair of pins. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W C : Type*} (T : Matrix Z W ℂ)

def masked : List (Mask Z W C) → Matrix Z W ℂ
| [] => T
| P :: L => P.act (masked L)

def full (L : List (Mask Z W C)) (z : Z) (w : W) :=
  (L.map fun P => P.atPin z w).prod

def separate (L : List (Mask Z W C)) (z y : Z) :=
  L.filter fun P => decide (P.cell z ≠ P.cell y)

def surviving (L : List (Mask Z W C)) (z y : Z) (w : W) :=
  full (separate L z y) z w * conj (full (separate L z y) y w)

theorem masked_apply (L : List (Mask Z W C)) (z : Z) (w : W) :
    masked T L z w = T z w * full L z w := by
  induction L with
  | nil => simp [masked,full]
  | cons P L ih =>
    rw [masked,Mask.act_apply,ih]
    simp only [full,List.map_cons,List.prod_cons]
    ring

theorem all_separated {L : List (Mask Z W C)} {z y : Z}
    (h : ∀ P ∈ L, P.cell z ≠ P.cell y) :
    separate L z y = L := by
  unfold separate
  exact List.filter_eq_self.mpr (fun P hP => decide_eq_true (h P hP))

variable [Fintype W]

def kernel (L : List (Mask Z W C)) :=
  Matrix.of fun z y => ∑ w, T z w * conj (T y w) * surviving L z y w

theorem kernel_apply (L : List (Mask Z W C)) (z y : Z) :
    kernel T L z y = ∑ w, T z w * conj (T y w) * surviving L z y w := rfl

theorem kernel_separated {L : List (Mask Z W C)} {z y : Z}
    (h : ∀ P ∈ L, P.cell z ≠ P.cell y) :
    kernel T L z y = gram (masked T L) z y := by
  rw [kernel_apply,gram_apply]
  apply sum_congr rfl
  intro w _
  rw [masked_apply,masked_apply,surviving,all_separated h,map_mul]
  ring

theorem kernel_common {L : List (Mask Z W C)} {z y : Z} {P : Mask Z W C}
    (h : P.cell z = P.cell y) :
    kernel T (P :: L) z y = kernel T L z y := by
  simp only [kernel_apply,surviving,separate,List.filter_cons]
  simp [h]

end CircleLists.Ordered

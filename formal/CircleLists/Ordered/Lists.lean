import CircleLists.Ordered.Localized

/-! Local list data carry pointwise support and error tests. The matrix majorant is a consequence. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped Matrix.Norms.L2Operator

variable {Z I J : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [Fintype J]

def remainder (U : Matrix Z Z ℂ) (F : I → Matrix Z Z ℂ) (E : J → Matrix Z Z ℂ) :=
  U - (∑ i, F i) - ∑ j, E j

/-- The remainder after the retained list F and bounded local errors E
is tested row by row, with positive weights w. -/
structure Lists (U : Matrix Z Z ℂ) (F : I → Matrix Z Z ℂ) (E : J → Matrix Z Z ℂ)
    (L H B : ℝ) where
  support : I → Finset Z
  errors : J → Finset Z
  u : J → ℝ
  w : Z → ℝ
  supported : ∀ i, Supported (support i) (F i)
  localized : ∀ j, Supported (errors j) (E j)
  self : ∀ i, (F i).IsHermitian
  signed : ∀ j, (E j).IsHermitian
  count : ∀ z, (hits support z:ℝ) ≤ L
  norms : ∀ j, ‖E j‖ ≤ u j
  overlap : ∀ z, loadAt errors u z ≤ B
  weight : ∀ z, 0 < w z
  rows : ∀ z, ∑ y, ‖remainder U F E z y‖ * w y ≤ H * w z

namespace Lists

variable {U : Matrix Z Z ℂ} {F : I → Matrix Z Z ℂ} {E : J → Matrix Z Z ℂ}
variable {L H B : ℝ} (P : Lists U F E L H B)

omit [Fintype Z] [DecidableEq Z] in
theorem self_sum (F : I → Matrix Z Z ℂ) (h : ∀ i, (F i).IsHermitian) :
    (∑ i, F i).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl (fun i _ => (h i).eq)

include P

theorem self_remainder (h : U.IsHermitian) : (remainder U F E).IsHermitian :=
  (h.sub (self_sum F P.self)).sub (self_sum E P.signed)

theorem comparison (h : U.IsHermitian) :
    U ≤ (H+B) • (1 : Matrix Z Z ℂ) + ∑ i, F i := by
  have hh := Schur.majorant (P.self_remainder h) P.weight P.rows
  have hb := local_errors P.signed P.localized P.norms P.overlap
  have hu := add_le_add hh hb
  rw [remainder,sub_add_cancel] at hu
  have he : (H+B) • (1 : Matrix Z Z ℂ) = H • 1 + B • 1 := add_smul _ _ _
  rw [he]
  exact sub_le_iff_le_add.mp hu

end Lists

end CircleLists.Ordered

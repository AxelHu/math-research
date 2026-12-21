import CircleLists.Ordered.SmallIntegral

/-! Pull back the masks to an arbitrary tuple of pins. Repetitions and coincidences are allowed. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C I : Type*} (v : I → Z)

def restrictMask (P : Mask Z W C) : Mask I W C :=
  ⟨P.cell ∘ v, P.val, P.contract⟩

theorem restrict_nested {D : List (Mask Z W C)} (h : nested D) :
    nested (D.map (restrictMask v)) := by
  rw [nested,List.pairwise_map]
  exact List.Pairwise.imp (fun {P Q} hPQ i j hij => @hPQ (v i) (v j) hij) h

theorem restrict_full (D : List (Mask Z W C)) (i : I) (w : W) :
    full (D.map (restrictMask v)) i w = full D (v i) w := by
  rw [full,List.map_map]
  rfl

theorem restrict_separate (D : List (Mask Z W C)) (i j : I) :
    separate (D.map (restrictMask v)) i j =
      (separate D (v i) (v j)).map (restrictMask v) := by
  rw [separate,List.filter_map]
  rfl

theorem restrict_surviving (D : List (Mask Z W C)) (i j : I) (w : W) :
    surviving (D.map (restrictMask v)) i j w = surviving D (v i) (v j) w := by
  rw [surviving,restrict_separate,restrict_full,restrict_full]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable {D : Ω → List (Mask Z W C)}

theorem restrict_admissible (h : Admissible D) :
    Admissible (fun ω => (D ω).map (restrictMask v)) where
  nestedLists ω := restrict_nested v (h.nestedLists ω)
  factors i := by
    simp only [restrict_full]
    exact h.factors (v i)
  pairs i j := by
    simp only [restrict_surviving]
    exact h.pairs (v i) (v j)

end Average

end CircleLists.Ordered

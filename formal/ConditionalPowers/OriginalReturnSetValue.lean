import ConditionalPowers.OriginalReturnLocality
import ConditionalPowers.OriginalReturnAffineBox

/-! Set dimension from the unplaced measure formula. The same value
computes all finite powers. For affine observations the tame covering
assumption drops out altogether. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalCountablePlanes OriginalPlaneSetPassage

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F}
namespace Axes
variable (A : S.Axes)

theorem set_value (sep : S.Separated) (exactness : A.Exact) (formula : A.Formula Y)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    let X := G '' (S.X ∩ O)
    let d := A.value O G
    dimH X = ENNReal.ofReal d ∧
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n X) = ENNReal.ofReal (n*d)) ∧
    (S.X ⊆ O → BoxProducts.coversAtMost X ⟨d,A.value_nonneg O G exactness⟩) := by
  classical
  let H := O.piecewise G (fun _ => 0)
  have mg : Measurable H :=
    an.continuousOn.measurable_piecewise continuous_zero.continuousOn ou.measurableSet
  have eq : EqOn G H O := by
    intro x hx
    simp [H,hx]
  have ah : AnalyticOnNhd ℝ H O := by
    intro x hx
    apply (an x hx).congr
    filter_upwards [ou.mem_nhds hx] with y hy
    exact eq hy
  have th := A.dimensions exactness ou hit mg ah (cover.congr ou eq)
    (A.placed_formula sep formula ou conn mg ah)
  have same : G '' (S.X ∩ O) = H '' (S.X ∩ O) := image_congr (eq.mono inter_subset_right)
  refine ⟨?_,?_,?_⟩
  · rw [same,A.value_congr ou eq]
    exact th.1
  · rw [same,A.value_congr ou eq]
    exact th.2.1
  · intro all
    have h := A.local_box exactness ou S.compact_X all an cover
    simpa only [inter_eq_self_of_subset_left all,inter_self] using h

theorem affine_value (sep : S.Separated) (exactness : A.Exact) (formula : A.Formula Y)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    (L : F →L[ℝ] Y) (v : Y) :
    let G := fun x => L x + v
    let X := G '' (S.X ∩ O)
    let d := A.value O G
    dimH X = ENNReal.ofReal d ∧
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n X) = ENNReal.ofReal (n*d)) ∧
    (S.X ⊆ O → BoxProducts.coversAtMost X ⟨d,A.value_nonneg O G exactness⟩) :=
  A.set_value sep exactness formula ou conn hit
    (fun x _ => (L.analyticAt x).add analyticAt_const) (S.affine_cover O L v)

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources

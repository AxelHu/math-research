import CutOverlaps.QuotientOrbit

/-! Fixed dual coordinates read off the component in the orbit
span. Together with the transverse projection they reconstruct
the ambient vector. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Module Submodule Finset
variable {K I : Type*} [Fintype K] [Fintype I]
    {v : I → Space K} {V : Plane K}

abbrev Row (K : Type*) [Fintype K] := Space K →L[ℝ] ℝ

structure DualRows (V : Plane K) (v : I → Space K) where
  coord : I → Row K
  dual : ∀ i j, coord i (v j) = if j = i then 1 else 0
  split : ∀ x, perpendicular V x + ∑ i, coord i x • v i = x
  within : ∀ i, v i ∈ V

theorem rows_exist (li : LinearIndependent ℝ v) (eq : span ℝ (Set.range v) = V) :
    Nonempty (DualRows V v) := by
  subst V
  let W := span ℝ (Set.range v)
  let e := Basis.span li
  let L (i : I) : Row K := (e.coord i).toContinuousLinearMap.comp W.orthogonalProjection
  refine ⟨⟨L,?_,?_,fun i => subset_span (Set.mem_range_self i)⟩⟩
  · intro i j
    change e.coord i (W.orthogonalProjection (v j)) = _
    have ej : (e j : Space K) = v j := Basis.coe_span_apply _ _
    rw [←ej,orthogonalProjection_mem_subspace_eq_self,Basis.coord_apply]
    exact e.repr_self_apply j i
  intro x
  have e' := congrArg W.subtype (e.sum_repr (W.orthogonalProjection x))
  rw [map_sum] at e'
  have eq' : ∑ i, L i x • v i = W.starProjection x := by
    refine Eq.trans (sum_congr rfl ?_) e'
    intro i _
    rw [map_smul]
    change e.repr (W.orthogonalProjection x) i • v i =
      e.repr (W.orthogonalProjection x) i • ((e i : W) : Space K)
    rw [show (e i : Space K) = v i from Basis.coe_span_apply _ _]
  rw [eq']
  exact split_plane W x

namespace DualRows
variable (R : DualRows V v)

def weight := ∑ i, ‖R.coord i‖

theorem weight_nn : 0 ≤ R.weight := sum_nonneg fun _ _ => norm_nonneg _
theorem coord_le (i : I) : ‖R.coord i‖ ≤ R.weight :=
  single_le_sum (f := fun j => ‖R.coord j‖) (fun _ _ => norm_nonneg _) (mem_univ i)

theorem reconstruct (unit : ∀ i, ‖v i‖ = 1) {x : Space K} {a b : ℝ}
    (transverse : ‖perpendicular V x‖ ≤ a)
    (coordinates : ∀ i, |R.coord i x| ≤ b) :
    ‖x‖ ≤ a + Fintype.card I * b := by
  conv_lhs => rw [←R.split x]
  apply (norm_add_le _ _).trans
  refine add_le_add transverse ((norm_sum_le _ _).trans ?_)
  refine le_trans (sum_le_sum (g := fun _ => b) ?_) ?_
  · intro i _
    rw [norm_smul,unit i,mul_one,Real.norm_eq_abs]
    exact coordinates i
  rw [sum_const,card_univ,nsmul_eq_mul]

end DualRows

end CutOverlaps.Dictionary.Past.Quotient

import Escape.Eigenline
import Escape.Criterion

/-! # Critical singularity for proper projections from the original hypotheses -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Conclusion

open Matrix
open MeasureTheory FlagRecovery.Barrier
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} {n : ℕ} {A : L → InvertibleMatrix I}
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
open Address Irreducible Projection

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem reverse_rows (A : L → InvertibleMatrix I) (r : ℕ) (w : List L) :
    product (plain (rowAction r A)) w.reverse =
      LinearMap.adjoint (product (fun i ↦ forward r (A i)) w) := by
  induction w with
  | nil => rw [List.reverse_nil,Irreducible.product,Irreducible.product,LinearMap.adjoint_id]
  | cons i w ih =>
    rw [List.reverse_cons,Irreducible.product,LinearMap.adjoint_comp]
    have h : plain (rowAction r A) i = LinearMap.adjoint (forward r (A i)) := by
      change pull r (A i) = _
      rw [pull,compound_transpose,← star_eq,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    apply LinearMap.ext
    intro x
    rw [product_pair,ih,LinearMap.comp_apply]
    rw [Irreducible.product,LinearMap.comp_apply,Irreducible.product,LinearMap.id_apply,h]

theorem exterior_test (hp : ∀ i, 0 < p.real {i}) (hr : 0 < r) (hu : r < Fintype.card I)
    (hs : Strong (fun i ↦ forward r (A i)))
    (hprox : ∃ w, Proximal (product (fun i ↦ forward r (A i)) w)) :
    ∃ n : ℕ, Nonempty (Test p (rowAction r A) n) := by
  obtain ⟨w,hw⟩ := hprox
  apply finite_test (proper_dim hr hu) hp (row_strong A hs)
  apply proximal_limit (w := w.reverse)
  rw [reverse_rows]
  exact hw.adjoint

variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]

/-- Volume D, Theorem 5.1, singularity in the proper projection case.
There is no required inequality with the transversality threshold one half. -/
theorem singular
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (hr : 0 < r) (hu : r < Fintype.card I)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hs : Strong (fun i ↦ forward r (A i)))
    (hprox : ∃ w, Proximal (product (fun i ↦ forward r (A i)) w))
    (hc : Critical p A r)
    (b : L → Space I) (X : Frame I r) :
    ((iid p).map (coded (affine (fun i ↦ (A i).val.toEuclideanLin) b))).map X.read ⟂ₘ ν := by
  obtain ⟨_,⟨t⟩⟩ := exterior_test hp hr hu hs hprox
  exact t.singular hp hr hu hρ hl small hs hc b X

end Conclusion

end Escape
end

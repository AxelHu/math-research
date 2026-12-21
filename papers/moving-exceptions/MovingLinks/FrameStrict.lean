import MovingLinks.MatrixParameters
import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.AddressFrames

/-! Full projection dimension and strict gain in every new row
can be tested before applying a stopped-word frame. This also works
at a limit frame, with no chosen basis for a kernel. -/
noncomputable section
namespace MovingLinks
open Function Set Module ConditionalPowers MovingExceptions.Strips
open PhysicalJointRows

variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k : ℕ}

def transport (e : Y ≃L[ℝ] X) (G : Y →L[ℝ] Y) : X →L[ℝ] X :=
  e.toContinuousLinearMap.comp (G.comp e.symm.toContinuousLinearMap)

theorem transport_comp (e : Y ≃L[ℝ] X) (G : Y →L[ℝ] Y) (y : Y) :
    transport e G (e y) = e (G y) := by simp [transport]

theorem transport_bij (e : Y ≃L[ℝ] X) {G : Y →L[ℝ] Y} (h : Bijective G) :
    Bijective (transport e G) := e.bijective.comp (h.comp e.symm.bijective)

theorem compact_transport (e : Y ≃L[ℝ] X) {S : Set (Y →L[ℝ] Y)} (hs : IsCompact S) :
    IsCompact (transport e '' S) :=
  hs.image (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))

def Strict (e : Y ≃L[ℝ] X) (P : X →L[ℝ] Target k)
    (dim : (Y →L[ℝ] (Fin k → ℝ)) → ℝ)
    (joint : (Y →L[ℝ] (Option (Fin k) → ℝ)) → ℝ) : Prop :=
  dim ((EuclideanTailCap.supMap k).comp (P.comp e.toContinuousLinearMap)) = k ∧
  ∀ L : X →L[ℝ] ℝ, (∃ v, P v = 0 ∧ L v ≠ 0) →
    (k : ℝ) < joint ((join ((EuclideanTailCap.supMap k).comp P) L).comp e.toContinuousLinearMap)

variable [FiniteDimensional ℝ X]

theorem transported {e : Y ≃L[ℝ] X} {P : X →L[ℝ] Target k}
    {dim : (Y →L[ℝ] (Fin k → ℝ)) → ℝ}
    {joint : (Y →L[ℝ] (Option (Fin k) → ℝ)) → ℝ}
    (h : Strict e P dim joint) {G : Y →L[ℝ] Y} (hi : Bijective G)
    (hd : ∀ Q, dim (Q.comp G) = dim Q) (hj : ∀ Q, joint (Q.comp G) = joint Q) :
    Strict e (P.comp (transport e G)) dim joint := by
  let T := transport e G
  let F := (LinearEquiv.ofBijective T.toLinearMap (transport_bij e hi)).toContinuousLinearEquiv
  let π := EuclideanTailCap.supMap k
  constructor
  · have he : π.comp ((P.comp T).comp e.toContinuousLinearMap) =
        (π.comp (P.comp e.toContinuousLinearMap)).comp G := by
      ext y i
      change π (P (transport e G (e y))) i = π (P (e (G y))) i
      rw [transport_comp]
    exact (congrArg dim he).trans ((hd _).trans h.1)
  · rintro L ⟨v,hv,hl⟩
    let R := L.comp F.symm.toContinuousLinearMap
    have hh : ∀ y, R (T y) = L y := by
      intro y
      change L (F.symm (F y)) = _
      rw [F.symm_apply_apply]
    have he : (join (π.comp (P.comp T)) L).comp e.toContinuousLinearMap =
        ((join (π.comp P) R).comp e.toContinuousLinearMap).comp G := by
      ext y i
      cases i with
      | none =>
        change L (e y) = R (e (G y))
        rw [← transport_comp]
        exact (hh _).symm
      | some j =>
        change π (P (transport e G (e y))) j = π (P (e (G y))) j
        rw [transport_comp]
    have hs := h.2 R ⟨T v,hv,by rwa [hh]⟩
    exact hs.trans_eq ((hj _).symm.trans (congrArg joint he.symm))

end MovingLinks

import ConditionalPowers.OriginalFrameStrict
import ConditionalPowers.InvertibleFrames
import ConditionalPowers.PhysicalJointRows
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalStoppedOrbitStrict
open PhysicalJointRows NormalizedWordOperator
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The true central orbit inherits dimension and all independent-row
gains from a single unframed differential; it is not necessary to
postulate a strictness test separately on each limit frame. -/
theorem orbit {k:ℕ} (e:(∀ i,T i)≃L[ℝ]F) (P:(∀ i,T i)→L[ℝ]E k)
    (L:∀ i,A i→T i→L[ℝ]T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖) {B:ℝ} (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (D:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (J:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (di:∀ Q C,C∈closure (frames L d pad) → D (Q.comp C)=D Q)
    (ji:∀ Q C,C∈closure (frames L d pad) → J (Q.comp C)=J Q)
    (full:D ((EuclideanTailCap.supMap k).comp P)=k)
    (gain:∀ (ℓ:F→L[ℝ]ℝ) (w:F),P (e.symm w)=0 → ℓ w≠0 →
      (k:ℝ)<J ((join ((EuclideanTailCap.supMap k).comp (P.comp e.symm.toContinuousLinearMap)) ℓ).comp e.toContinuousLinearMap)):
    let orbit:=(fun C=>P.comp (C.comp e.symm.toContinuousLinearMap)) '' closure (frames L d pad)
    (∀ Q∈orbit,D ((EuclideanTailCap.supMap k).comp (Q.comp e.toContinuousLinearMap))=k) ∧
    (∀ Q∈orbit,∀ v:F,‖v‖=1 → Q v=0 → (k:ℝ)<J ((join ((EuclideanTailCap.supMap k).comp Q) (innerSL ℝ v)).comp e.toContinuousLinearMap)):=by
  intro orbit;constructor
  · rintro _ ⟨C,hC,rfl⟩
    have eq:(EuclideanTailCap.supMap k).comp ((P.comp (C.comp e.symm.toContinuousLinearMap)).comp e.toContinuousLinearMap)=((EuclideanTailCap.supMap k).comp P).comp C:=by ext v i;simp
    rw [eq,di _ _ hC,full]
  · rintro _ ⟨C,hC,rfl⟩ v unit ker
    let B':(∀ i,T i)≃L[ℝ](∀ i,T i):=(LinearEquiv.ofBijective C.toLinearMap (InvertibleFrames.bijective L d pad hL hB hmax C hC)).toContinuousLinearEquiv
    let M:F≃L[ℝ]F:=(e.symm.trans B').trans e
    let Q:F→L[ℝ](Fin k→ℝ):=(EuclideanTailCap.supMap k).comp (P.comp e.symm.toContinuousLinearMap)
    let law:=fun q:F→L[ℝ](Option (Fin k)→ℝ)=>J (q.comp e.toContinuousLinearMap)
    have inv (q:F→L[ℝ](Option (Fin k)→ℝ)):law (q.comp M.toContinuousLinearMap)=law q:=by
      have eq:(q.comp M.toContinuousLinearMap).comp e.toContinuousLinearMap=(q.comp e.toContinuousLinearMap).comp C:=by
        apply ContinuousLinearMap.ext;intro y;change q (e (B' (e.symm (e y))))=q (e (C y));rw [e.symm_apply_apply];rfl
      exact (congrArg J eq).trans (ji _ _ hC)
    have gain' (ℓ:F→L[ℝ]ℝ) (w:F) (hw:Q w=0) (nz:ℓ w≠0):(k:ℝ)<law (join Q ℓ):=by
      apply gain ℓ w _ nz;exact (WithLp.linearEquiv 2 ℝ (Fin k→ℝ)).injective hw
    have equal:Q.comp M.toContinuousLinearMap=(EuclideanTailCap.supMap k).comp (P.comp (C.comp e.symm.toContinuousLinearMap)):=by
      apply ContinuousLinearMap.ext;intro y;change (EuclideanTailCap.supMap k) (P (e.symm (e (B' (e.symm y)))))=_;rw [e.symm_apply_apply];rfl
    have zero:(Q.comp M.toContinuousLinearMap) v=0:=by rw [equal];simp only [ContinuousLinearMap.comp_apply,ker,map_zero]
    have h:=OriginalFrameStrict.framed Q M law inv gain' v unit zero
    rw [equal] at h;exact h
#print axioms orbit
end ConditionalPowers.OriginalStoppedOrbitStrict

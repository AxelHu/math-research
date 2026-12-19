import ConditionalPowers.OriginalFinitePivots
import ConditionalPowers.TubeGridLabels
import ConditionalPowers.OriginalPlaneChartMetric
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPlaneAtlas
open OriginalFinitePivots
abbrev E:=TubeGridLabels.E
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
abbrev Index (m k:ℕ):={J:Set (Fin m) // Nat.card J=k}
def headEq {m k:ℕ} (j:Index m k):(j.val→ℝ)≃L[ℝ]E k:=by
  classical
  exact ContinuousLinearEquiv.ofFinrankEq (by simpa [Nat.card_eq_fintype_card] using j.property)
def tailEq {m k:ℕ} (j:Index m k):((j.valᶜ:Set (Fin m))→ℝ)≃L[ℝ]E (m-k):=by
  classical
  have card:Fintype.card j.val=k:=by simpa [Nat.card_eq_fintype_card] using j.property
  exact ContinuousLinearEquiv.ofFinrankEq (by simp [Fintype.card_compl_set,card])
def matrixEq (k ℓ:ℕ): E (k*ℓ)≃L[ℝ](E ℓ→L[ℝ]E k):=by
  apply ContinuousLinearEquiv.ofFinrankEq
  rw [←(LinearMap.toContinuousLinearMap : (E ℓ→ₗ[ℝ]E k)≃ₗ[ℝ](E ℓ→L[ℝ]E k)).finrank_eq,Module.finrank_linearMap]
  simp [mul_comm]
def H {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k):Z→L[ℝ]E k:=(headEq j).toContinuousLinearMap.comp (head B j.val).toContinuousLinearMap
def T {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k):Z→L[ℝ]E (m-k):=(tailEq j).toContinuousLinearMap.comp (head B j.valᶜ).toContinuousLinearMap
def R {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k):E k→L[ℝ]Z:=(put B j.val).toContinuousLinearMap.comp (headEq j).symm.toContinuousLinearMap
def Q {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k) (a:E (k*(m-k))):Z→L[ℝ]E k:=H B j+(matrixEq k (m-k) a).comp (T B j)
theorem coords {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k) (z:Z) (h:H B j z=0) (t:T B j z=0):z=0:=by
  have h₁:head B j.val z=0:=(headEq j).map_eq_zero_iff.mp h
  have h₂:head B j.valᶜ z=0:=(tailEq j).map_eq_zero_iff.mp t
  have eq:=LinearMap.congr_fun (reconstruct B j.val) z
  change put B j.val (head B j.val z)+put B j.valᶜ (head B j.valᶜ z)=z at eq
  simpa [h₁,h₂] using eq.symm
theorem inverse {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k) (a:E (k*(m-k))) (y:E k):Q B j a (R B j y)=y:=by
  let v:=(headEq j).symm y
  have h₁:head B j.val (put B j.val v)=v:=LinearMap.congr_fun (right B j.val) _
  have h₂:head B j.valᶜ (put B j.val v)=0:=LinearMap.congr_fun (cross B j.val) _
  change headEq j (head B j.val (put B j.val v))+matrixEq k (m-k) a (tailEq j (head B j.valᶜ (put B j.val v)))=y
  rw [h₁,h₂,map_zero,map_zero,add_zero];exact (headEq j).apply_symm_apply _
theorem lip {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (j:Index m k):∃ K,LipschitzWith K (Q B j):=by
  let M : E (k*(m-k))→ₗ[ℝ](Z→L[ℝ]E k) := {
    toFun:=fun a=>(matrixEq k (m-k) a).comp (T B j)
    map_add':=by intro a b;ext x;simp
    map_smul':=by intro c a;ext x;simp }
  let f:=M.toContinuousLinearMap
  refine ⟨‖f‖₊,LipschitzWith.of_dist_le_mul (fun a b=>?_)⟩
  change dist (H B j+f a) (H B j+f b)≤_
  rw [dist_add_left];exact f.lipschitz.dist_le_mul a b
/-- The charts depend only on the fixed ambient basis and coordinate
pivot. Every actual k-plane appears in a chart with a common right
inverse, and its projector is exactly the chart's orthogonal projector. -/
theorem cover {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (W:Submodule ℝ Z) (hw:Module.finrank ℝ W=k):
    ∃ (j:Index m k) (a:E (k*(m-k))),(Q B j a).kerᗮ=W:=by
  classical
  have sur:Surjective W.orthogonalProjection:=fun y=>⟨(y:Z),W.orthogonalProjection_mem_subspace_eq_self y⟩
  obtain ⟨J,hJ,L,A,fac⟩:=OriginalFinitePivots.cover B W.orthogonalProjection.toLinearMap sur
  let j:Index m k:=⟨J,by simpa [Nat.card_eq_fintype_card,hw] using hJ⟩
  let M: E (m-k)→L[ℝ]E k:=(headEq j).toContinuousLinearMap.comp (A.toContinuousLinearMap.comp (tailEq j).symm.toContinuousLinearMap)
  let a:=(matrixEq k (m-k)).symm M
  have hm:matrixEq k (m-k) a=M:=(matrixEq k (m-k)).apply_symm_apply _
  have eq (z:Z):Q B j a z=headEq j (L.symm (W.orthogonalProjection z)):=by
    have fz:=LinearMap.congr_fun fac z
    change W.orthogonalProjection z=L (head B J z+A (head B Jᶜ z)) at fz
    rw [fz,LinearEquiv.symm_apply_apply,map_add]
    change headEq j (head B J z)+matrixEq k (m-k) a (tailEq j (head B Jᶜ z))=_
    rw [hm];congr 1
    change headEq j (A ((tailEq j).symm (tailEq j _)))=_
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨j,a,?_⟩
  have ker:(Q B j a).ker=Wᗮ:=by
    ext x;change Q B j a x=0 ↔ x∈Wᗮ
    rw [eq,(headEq j).map_eq_zero_iff,L.symm.map_eq_zero_iff]
    exact W.orthogonalProjection_eq_zero_iff
  rw [ker,Submodule.orthogonal_orthogonal]
#print axioms matrixEq
#print axioms inverse
#print axioms cover
end ConditionalPowers.OriginalPlaneAtlas

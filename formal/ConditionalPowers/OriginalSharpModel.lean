import ConditionalPowers.OriginalSharpIncidence
import Mathlib.Tactic
noncomputable section
open Function Set MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpModel
abbrev E (n:ℕ):=EuclideanSpace ℝ (Fin n)
abbrev X (a c d:ℕ):=E (a+1+c+d)
abbrev Y (a:ℕ):=E a × ℝ
abbrev T (c d:ℕ):=E c × E d
def split (a c d:ℕ):X a c d≃L[ℝ](Y a×T c d):=ContinuousLinearEquiv.ofFinrankEq (by simp [X,Y,T,E,Module.finrank_prod];omega)
def injectCube (a c d:ℕ):(E a×E c)→ₗ[ℝ]X a c d where
  toFun v:=(split a c d).symm ((v.1,0),(v.2,0))
  map_add' u v:=by rw [←map_add];congr 1;exact Prod.ext (Prod.ext rfl (zero_add _).symm) (Prod.ext rfl (zero_add _).symm)
  map_smul' k v:=by change (split a c d).symm _ = k • (split a c d).symm _;rw [←map_smul];congr 1;exact Prod.ext (Prod.ext rfl (smul_zero k).symm) (Prod.ext rfl (smul_zero k).symm)
def cubeSpan (a c d:ℕ):Submodule ℝ (X a c d):=(injectCube a c d).range
theorem cube_rank (a c d:ℕ):Module.finrank ℝ (cubeSpan a c d)=a+c:=by
  have inj:Injective (injectCube a c d):=by
    intro u v h
    have hh:= (split a c d).symm.injective h
    exact Prod.ext (congrArg (fun z:Y a×T c d=>z.1.1) hh) (congrArg (fun z:Y a×T c d=>z.2.1) hh)
  simpa [cubeSpan,E,Module.finrank_prod] using LinearMap.finrank_range_of_inj inj
/-- Equality in the determinantal Grassmann bound in every ambient tail dimension, including c=0. Here k=a+1, v=a+c and m=a+1+c+d. -/
theorem dimension (a c d:ℕ):
    dimH (OriginalGlobalSchubert.variety (a+1) (cubeSpan a c d) a)=(((a+1)*(c+d)-c:ℕ):ℝ≥0∞):=by
  let e:=split a c d
  let H: X a c d→L[ℝ]Y a := (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
  let D: X a c d→L[ℝ]T c d:=(ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  let R:Y a→L[ℝ]X a c d:=e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  let S:T c d→L[ℝ]X a c d:=e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  let f:Y a→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ _ _
  let W:Submodule ℝ (T c d):=(LinearMap.inl ℝ (E c) (E d)).range
  have wr:Module.finrank ℝ W=c:=by simpa [W,E] using LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R:=ℝ) (M:=E c) (M₂:=E d))
  have hR (y):H (R y)=y:=by simp [H,R]
  have dR (y):D (R y)=0:=by simp [D,R]
  have dS (t):D (S t)=t:=by simp [D,S]
  have nf:f≠0:=by intro eq;have h:=congrArg (fun L:Y a→L[ℝ]ℝ=>L (0,1)) eq;change (1:ℝ)=0 at h;exact one_ne_zero h
  have hV (v) (hv:v∈cubeSpan a c d):f (H v)=0:=by
    obtain ⟨u,rfl⟩:=hv
    change (e (e.symm ((u.1,0),(u.2,0)))).1.2=0
    rw [e.apply_symm_apply]
  have dV (v) (hv:v∈cubeSpan a c d):D v∈W:=by
    obtain ⟨u,rfl⟩:=hv
    refine ⟨u.2,?_⟩
    change (u.2,0)=(e (e.symm ((u.1,0),(u.2,0)))).2
    rw [e.apply_symm_apply]
  have lo:=OriginalSharpIncidence.lower H D R S hR dR dS f nf (cubeSpan a c d) W hV dV
  rw [wr] at lo
  have vdim:=cube_rank a c d
  have kdim:Module.finrank ℝ (X a c d)=a+1+c+d:=by simp [X,E]
  let basis:Module.Basis (Fin (a+1+c+d)) ℝ (X a c d):=(Module.finBasis ℝ _).reindex (finCongr kdim)
  have up:=OriginalGlobalSchubert.bound (k:=a+1) basis (cubeSpan a c d) a (by omega) (by omega)
  have eq:a+1+c+d-(a+1)=c+d:=by omega
  rw [vdim,eq] at up
  simpa [Y,T,E,Module.finrank_prod] using le_antisymm (by simpa using up) lo
#print axioms cube_rank
#print axioms dimension
end ConditionalPowers.OriginalSharpModel

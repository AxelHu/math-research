import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalAddressSpan
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
/-- The original convention of taking each factor's affine span, rather than a separate nonconcentration assumption on the product. -/
theorem rows (code:∀ i,A i→T i) (pad:∀ i,A i) (span:∀ i,affineSpan ℝ (range (code i))=⊤)
    (P:(∀ i,T i)→L[ℝ]ℝ) (unit:‖P‖=1):∃ x y:(∀ i,A i),P (fun i=>code i (x i))≠P (fun i=>code i (y i)):=by
  classical
  by_contra! h
  let base:=fun i=>code i (pad i)
  have flat (i:I) (u:A i):P (Pi.single i (code i u))=P (Pi.single i (base i)):=by
    have change1:(fun j=>code j (Function.update pad i u j))-base=Pi.single i (code i u-base i):=by
      funext j;by_cases e:j=i
      · subst j;simp [base]
      · simp [Function.update_of_ne e,Pi.single_eq_of_ne e,base]
    have zero:=sub_eq_zero.mpr (h (Function.update pad i u) pad)
    rw [←map_sub] at zero
    change P ((fun j=>code j (Function.update pad i u j))-base)=0 at zero
    rw [change1] at zero
    have eq:Pi.single i (code i u-base i)=Pi.single i (code i u)-Pi.single i (base i):=
      (LinearMap.single ℝ T i).map_sub _ _
    rwa [eq,map_sub,sub_eq_zero] at zero
  have all (i:I) (z:T i):P (Pi.single i z)=0:=by
    let L:=P.toLinearMap.comp (LinearMap.single ℝ T i)
    let B:T i→ᵃ[ℝ]ℝ:=AffineMap.const ℝ (T i) (P (Pi.single i (base i)))
    have agree:(range (code i)).EqOn L.toAffineMap B:=by rintro _ ⟨u,rfl⟩;exact flat i u
    have eq:=AffineMap.ext_on (span i) agree
    have c:L z=B z:=congrArg (fun f:T i→ᵃ[ℝ]ℝ=>f z) eq
    have d:L 0=B 0:=congrArg (fun f:T i→ᵃ[ℝ]ℝ=>f 0) eq
    change L z=0;exact c.trans ((show B z=B 0 from rfl).trans (d.symm.trans (map_zero L)))
  have n:P=0:=by
    ext x
    change P x=0
    calc
      P x=P (∑ i,Pi.single i (x i)):=congrArg P (Finset.univ_sum_single x).symm
      _ = 0:=by rw [map_sum];exact Finset.sum_eq_zero fun i _=>all i _
  simp [n] at unit
#print axioms rows
end ConditionalPowers.OriginalAddressSpan

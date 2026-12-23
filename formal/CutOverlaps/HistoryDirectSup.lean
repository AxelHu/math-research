import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectRigidity
import Mathlib.Topology.ContinuousMap.Compact

/-!
The actual normed space is a subspace of C(I,𝕜). Only analytic restrictions
belong to it. Its ambient completion is never used in the avoidance step.
-/

/-! Scalar extension of #246, DirectSup. -/

noncomputable section

open Set

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Restrictions of functions analytic at every point of the base set. -/
def analyticRestrictions (I : Set 𝕜) : Submodule 𝕜 C(I, 𝕜) where
  carrier := {v | ∃ f : 𝕜 → 𝕜, AnalyticOnNhd 𝕜 f I ∧ ∀ x : I, v x = f x}
  zero_mem' := ⟨0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := by
    rintro v w ⟨f, hf, hv⟩ ⟨g, hg, hw⟩
    exact ⟨f + g, fun x hx => (hf x hx).add (hg x hx),
      fun x => congrArg₂ (· + ·) (hv x) (hw x)⟩
  smul_mem' := by
    rintro c v ⟨f,hf,hv⟩
    exact ⟨fun x => c * f x, fun x hx => analyticAt_const.mul (hf x hx),
      fun x => congrArg (c * ·) (hv x)⟩

abbrev AnalyticField (I : Set 𝕜) := ↥(analyticRestrictions I)

namespace AnalyticField

variable {I : Set 𝕜}

/-- Restrict a scalar analytic function, with the induced sup norm when
the base set is compact. -/
def ofAnalytic (f : 𝕜 → 𝕜) (hf : AnalyticOnNhd 𝕜 f I) : AnalyticField I :=
  ⟨⟨fun x => f x, continuous_iff_continuousAt.mpr fun x =>
    (hf x x.property).continuousAt.comp continuous_subtype_val.continuousAt⟩,
    f, hf, fun _ => rfl⟩

/-- The representative used for analytic differentiation may be chosen
arbitrarily. The faithful linear coordinates are the restrictions. -/
def fields (I : Set 𝕜) : GermFields I (AnalyticField I) where
  read :=
    { toFun := fun v => v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  faithful := by
    intro v w he
    exact Subtype.ext (ContinuousMap.ext (fun x => congrFun he x))
  f v := Classical.choose v.property
  analytic v := (Classical.choose_spec v.property).1
  agree v := (Classical.choose_spec v.property).2

def pullback (f : 𝕜 → 𝕜) (hf : AnalyticOnNhd 𝕜 f I) (hm : MapsTo f I I)
    (hd : ∀ x ∈ I, deriv f x ≠ 0) : AnalyticField I →ₗ[𝕜] AnalyticField I where
  toFun v := ofAnalytic (fun x => (fields I).f v (f x) / deriv f x)
    (fun x hx => (((fields I).analytic v _ (hm hx)).comp (hf x hx)).div
      (hf x hx).deriv (hd x hx))
  map_add' v w := by
    apply (fields I).faithful
    ext x
    change (fields I).f (v + w) (f x) / deriv f x =
      (fields I).f v (f x) / deriv f x + (fields I).f w (f x) / deriv f x
    let y : I := ⟨f x, hm x.property⟩
    have he := congrFun (map_add (fields I).read v w) y
    simp only [Pi.add_apply, (fields I).agree] at he
    exact (congrArg (· / deriv f x) he).trans (add_div _ _ _)
  map_smul' c v := by
    apply (fields I).faithful
    ext x
    change (fields I).f (c • v) (f x) / deriv f x =
      c * ((fields I).f v (f x) / deriv f x)
    let y : I := ⟨f x, hm x.property⟩
    have he := congrFun (map_smul (fields I).read c v) y
    simp only [Pi.smul_apply, (fields I).agree, smul_eq_mul] at he
    exact (congrArg (· / deriv f x) he).trans (mul_div_assoc _ _ _)

theorem pullsBack {ι : Type*} (f : ι → 𝕜 → 𝕜) (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) I)
    (hm : ∀ i, MapsTo (f i) I I) (hd : ∀ i x, x ∈ I → deriv (f i) x ≠ 0) :
    PullsBack (fields I) (fun i => pullback (f i) (hf i) (hm i) (hd i)) f := by
  intro i v x hx
  exact ((fields I).agree (pullback (f i) (hf i) (hm i) (hd i) v) ⟨x,hx⟩).symm

end AnalyticField

end CutOverlaps.History.Direct

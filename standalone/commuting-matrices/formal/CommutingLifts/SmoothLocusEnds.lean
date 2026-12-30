module

public import CommutingLifts.SmoothLocusDimension

/-!
# The kernel and cokernel of the first operator

Write Q = V / XV and N = ker X. Fixed splittings give linear maps
on the full endomorphism algebra, even for operators that need not
preserve the relevant subspaces. For a commuting square AX = XA',
the formulas reduce to the true induced actions on (Cok X) and (Null X), as
`on_quotient` and `on_kernel` show.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

section
variable {U W L : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup L] [Module K L]

def sandwich (a : V →ₗ[K] U) (b : W →ₗ[K] L) :
    (L →ₗ[K] V) →ₗ[K] (W →ₗ[K] U) where
  toFun T := a.comp (T.comp b)
  map_add' T S := by ext x; simp
  map_smul' r T := by ext x; simp

end

variable (X : Module.End K V)

abbrev Cok (X : E) := V ⧸ LinearMap.range X
abbrev Null (X : E) := ↥(LinearMap.ker X)
abbrev project (X : E) := (LinearMap.range X).mkQ
abbrev embed (X : E) := (LinearMap.ker X).subtype

def sectionQ : (Cok X) →ₗ[K] V :=
  ((project X).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (LinearMap.range X).mkQ_surjective)).choose

theorem sectionQ_spec (x : Cok X) : project X (sectionQ X x) = x :=
  LinearMap.congr_fun ((project X).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (LinearMap.range X).mkQ_surjective)).choose_spec x

def retractN : V →ₗ[K] (Null X) :=
  ((embed X).exists_leftInverse_of_injective (LinearMap.ker X).ker_subtype).choose

theorem retractN_spec (x : Null X) : retractN X (embed X x) = x :=
  LinearMap.congr_fun
    ((embed X).exists_leftInverse_of_injective (LinearMap.ker X).ker_subtype).choose_spec x

def plus : E →ₗ[K] End K (Cok X) := sandwich (project X) (sectionQ X)

def minus : E →ₗ[K] End K (Null X) := sandwich (retractN X) (embed X)

theorem quotient_zero (v : V) : project X v = 0 ↔ v ∈ LinearMap.range X := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

theorem quotient_X (v : V) : project X (X v) = 0 :=
  (quotient_zero X _).mpr ⟨v,rfl⟩

theorem X_kernel (v : Null X) : X (embed X v) = 0 := LinearMap.mem_ker.mp v.property

variable {X} {A A' : Module.End K V}

theorem on_quotient (h : A * X = X * A') (v : V) :
    plus X A (project X v) = project X (A v) := by
  have hv : sectionQ X (project X v) - v ∈ LinearMap.range X :=
    (quotient_zero X _).mp (by rw [map_sub,sectionQ_spec,sub_self])
  obtain ⟨w,hw⟩ := hv
  change project X (A (sectionQ X (project X v))) = project X (A v)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hw, ← mul_apply_eq_comp,
    h, mul_apply_eq_comp, quotient_X]

theorem on_kernel (h : A * X = X * A') (v : Null X) :
    (embed X) (minus X A' v) = A' (embed X v) := by
  have hv : A' (embed X v) ∈ LinearMap.ker X := by
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← h,
      mul_apply_eq_comp, X_kernel, map_zero]
  exact congrArg (embed X) (retractN_spec X ⟨A' (embed X v),hv⟩)

theorem plus_mul (h : A * X = X * A') (B : E) :
    plus X (A * B) = plus X A * plus X B := by
  apply LinearMap.ext
  intro x
  exact (on_quotient h (B (sectionQ X x))).symm

theorem minus_mul (h : A * X = X * A') (B : E) :
    minus X (B * A') = minus X B * minus X A' := by
  apply LinearMap.ext
  intro v
  exact congrArg (fun y => retractN X (B y)) (on_kernel h v).symm

theorem plus_vanish (X B : E) : plus X (X * B) = 0 := by
  apply LinearMap.ext
  intro x
  exact quotient_X X (B (sectionQ X x))

theorem minus_vanish (X B : E) : minus X (B * X) = 0 := by
  apply LinearMap.ext
  intro x
  change retractN X (B (X (embed X x))) = 0
  rw [X_kernel,map_zero,map_zero]

end
end CommutingLifts.SmoothLocus

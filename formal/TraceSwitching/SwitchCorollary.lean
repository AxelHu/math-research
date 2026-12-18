import TraceSwitching.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-! The entire switching corollary from the trace-quotient theorem.
The latter's arithmetic surjectivity is an explicit hypothesis. -/

noncomputable section
open Algebra LinearMap Function

namespace TraceSwitching.SwitchCorollary

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def switched (ξ : E) (B : LinearMap.BilinForm K E) (x y : E) : E :=
  x*y+ξ*algebraMap K E (B x y)

def Regular (ξ : E) (B : LinearMap.BilinForm K E) : Prop :=
  ∀ x y, x≠0 → y≠0 → switched ξ B x y≠0

theorem trace_kernel (ξ : E) (B : LinearMap.BilinForm K E)
    (nx : ξ≠0) {y : E} (ny : y≠0) :
    (∃ x : E,x≠0 ∧ switched ξ B x y=0) ↔ B (ξ/y) y = -1 := by
  let φ (x : E) := algebraMap K E (B x y)
  have hom (x z : E) : φ (-(φ x)*z)= -(φ x)*φ z := by
    have eq : -(φ x)*z=(-(B x y)) • z := by simp [φ,Algebra.smul_def]
    rw [eq]
    change algebraMap K E (B.flip y ((-(B x y)) • z))=_
    rw [map_smul,smul_eq_mul,map_mul,map_neg]
    rfl
  have s := TraceSwitching.kernel ξ y nx ny φ hom
  change (∃ x : E,x≠0 ∧ x*y+ξ*φ x=0) ↔ _
  rw [s]
  change algebraMap K E (B (ξ/y) y) = -1 ↔ _
  rw [←map_one (algebraMap K E),←map_neg,(algebraMap K E).injective.eq_iff]

theorem regular_iff (ξ : E) (B : LinearMap.BilinForm K E) (nx : ξ≠0) :
    Regular ξ B ↔ ∀ y : E,y≠0 → B (ξ/y) y≠-1 := by
  constructor
  · intro h y ny eq
    obtain ⟨x,xx,s⟩ := (trace_kernel ξ B nx ny).mpr eq
    exact h x y xx ny s
  · intro h x y xx yy e
    exact h y yy ((trace_kernel ξ B nx yy).mp ⟨x,xx,e⟩)

section Finite

variable [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem trace_representation (B : LinearMap.BilinForm K E) :
    ∃ A : E→ₗ[K] E, ∀ x y,B x y=Algebra.trace K E (x*A y) := by
  let t := traceForm K E
  let e := t.toDual (traceForm_nondegenerate K E)
  let A := e.symm.toLinearMap.comp B.flip
  refine ⟨A,fun x y => ?_⟩
  have p : t (A y) x=B x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B:=t)
      (hB:=traceForm_nondegenerate K E) (B.flip y) x
  exact p.symm.trans (by rw [traceForm_apply,mul_comm])

/-- The exact avoidance consequence required from the paper's main
trace quotient theorem. If a value is missing, the operator is scalar. -/
def QuotientRigidity : Prop :=
  ∀ (L : E→ₗ[K] E), (∀ y : E,y≠0 → Algebra.trace K E (L y/y)≠-1) →
    ∃ a : E,∀ y,L y=a*y

theorem classified (rigid : QuotientRigidity (K:=K) (E:=E))
    (ξ : E) (nx : ξ≠0) (B : LinearMap.BilinForm K E) :
    Regular ξ B ↔ ∃ c : E,(∀ x y,B x y=Algebra.trace K E (c*x*y)) ∧
      Algebra.trace K E (ξ*c)≠-1 := by
  rw [regular_iff ξ B nx]
  constructor
  · intro avoid
    obtain ⟨A,e⟩ := trace_representation B
    let L := (LinearMap.mulLeft K ξ).comp A
    have e0 (y : E) : B (ξ/y) y=Algebra.trace K E (L y/y) := by
      rw [e]
      change Algebra.trace K E ((ξ/y)*A y)=Algebra.trace K E ((ξ*A y)/y)
      rw [div_mul_eq_mul_div]
    obtain ⟨a,aa⟩ := rigid L (fun y ny => e0 y ▸ avoid y ny)
    let c := a/ξ
    have sc (y : E) : A y=c*y := by
      have h : ξ*A y=a*y := aa y
      apply mul_left_cancel₀ nx
      rw [h,←mul_assoc,show ξ*c=a by dsimp [c]; field_simp]
    have coeff (x y : E) : B x y=Algebra.trace K E (c*x*y) := by
      rw [e,sc]
      congr 1
      ring
    refine ⟨c,coeff,?_⟩
    have nz := avoid 1 one_ne_zero
    rw [coeff,div_one,mul_one,mul_comm] at nz
    exact nz
  · rintro ⟨c,e,avo⟩ y yy
    rw [e,mul_assoc,div_mul_cancel₀ _ yy,mul_comm]
    exact avo

omit [Algebra.IsSeparable K E] in
/-- When the trace coefficient is admissible, the new multiplication
is ordinary multiplication followed by a linear automorphism. -/
theorem equivalent_output (ξ c : E) (h : Algebra.trace K E (ξ*c)≠-1) :
    ∃ T : E ≃ₗ[K] E, ∀ x y,
      T (x*y)=x*y+ξ*algebraMap K E (Algebra.trace K E (c*x*y)) := by
  let tr := (Algebra.trace K E).comp (LinearMap.mulLeft K c)
  let Q : E→ₗ[K] E := LinearMap.id+(LinearMap.mulLeft K ξ).comp ((Algebra.linearMap K E).comp tr)
  have qi : Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro x e
    change x+ξ*algebraMap K E (Algebra.trace K E (c*x))=0 at e
    have xeq : x=-(algebraMap K E (Algebra.trace K E (c*x)))*ξ := by linear_combination e
    by_contra xn
    have trnz : Algebra.trace K E (c*x)≠0 := by
      intro tr0
      exact xn (by simp [tr0] at xeq; exact xeq)
    let t := Algebra.trace K E (c*x)
    have cxeq : c*x=(-t) • (ξ*c) := by
      change c*x=_
      rw [Algebra.smul_def,map_neg]
      calc
        c*x=c*(-(algebraMap K E t)*ξ) := congrArg (c*·) xeq
        _=_ := by ring
    have r : t=(-t)*Algebra.trace K E (ξ*c) := by
      change Algebra.trace K E (c*x)=_
      rw [cxeq,map_smul,smul_eq_mul]
    apply h
    apply mul_left_cancel₀ trnz
    linear_combination r
  let T := LinearEquiv.ofBijective Q
    ⟨qi,(LinearMap.injective_iff_surjective (f:=Q)).mp qi⟩
  refine ⟨T,fun x y => ?_⟩
  change x*y+ξ*algebraMap K E (Algebra.trace K E (c*(x*y)))=_
  rw [mul_assoc]

end Finite

end TraceSwitching.SwitchCorollary

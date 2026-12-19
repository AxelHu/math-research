import MovingExceptions.KernelMotion
import MovingExceptions.AnalyticRemainder
import MovingExceptions.Frequencies

/-! Differentiate the matrix in the parameter before feeding in
a projected vector. In particular, the field below contains no
derivative of the vector used to test it. -/
noncomputable section
namespace MovingExceptions.Motion
open Strips Function Module ContinuousLinearMap
theorem analytic_flip {W E X Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : W → E →L[ℝ] X →L[ℝ] Y} {w : W}
    (h : AnalyticAt ℝ A w) :
    AnalyticAt ℝ (fun t => (A t).flip) w := by
  let S : (E →L[ℝ] X →L[ℝ] Y) →L[ℝ] X →L[ℝ] E →L[ℝ] Y :=
    (flipₗᵢ ℝ E X Y).toContinuousLinearEquiv.toContinuousLinearMap
  have hS := @ContinuousLinearMap.analyticAt ℝ _ (E →L[ℝ] X →L[ℝ] Y)
    _ _ (X →L[ℝ] E →L[ℝ] Y) _ _ S (A w)
  exact hS.comp h

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

def part (P : E × Y → X →L[ℝ] Target k) (t : E × Y) : E →L[ℝ] X →L[ℝ] Target k :=
  (fderiv ℝ P t).comp (ContinuousLinearMap.inl ℝ E Y)

def field (P : E × Y → X →L[ℝ] Target k) (t : E × Y) : X →L[ℝ] E →L[ℝ] Target k :=
  (part P t).flip.comp (project (P t))

def directions (P : E × Y → X →L[ℝ] Target k) (t : E × Y)
    (J : Submodule ℝ E) : Submodule ℝ (Target k) :=
  Submodule.span ℝ {w | ∃ u ∈ J, ∃ v, P t v = 0 ∧ part P t u v = w}

variable {P : E × Y → X →L[ℝ] Target k} {t : E × Y}

omit [CompleteSpace X] in
theorem analytic_part (ha : AnalyticAt ℝ P t) : AnalyticAt ℝ (part P) t :=
  analytic_comp ha.fderiv analyticAt_const

theorem analytic_field (ha : AnalyticAt ℝ P t) (hr : Surjective (P t)) :
    AnalyticAt ℝ (field P) t := by
  exact analytic_comp (analytic_flip (analytic_part ha)) ((analytic_project hr).comp ha)

theorem inl_sub (a b : E) (x : Y) :
    (ContinuousLinearMap.inl ℝ E Y) (b-a) = (b,x) - (a,x) := by
  simp [Prod.mk_sub_mk]

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem norm_inl (a b : E) (x : Y) :
    ‖(b,x) - (a,x)‖ = ‖b-a‖ := by
  simp [Prod.mk_sub_mk,Prod.norm_def]

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem norm_inr (a : E) (x y : Y) : ‖(a,y) - (a,x)‖ = ‖y-x‖ := by
  simp [Prod.mk_sub_mk,Prod.norm_def]

variable {s : Set (E × Y)}

omit [CompleteSpace X] in
theorem taylor (hs : IsCompact s) (hv : Convex ℝ s) (ha : AnalyticOnNhd ℝ P s) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t ∈ s, ‖part P t‖ ≤ L) ∧
      ∀ x a b, (a,x) ∈ s → (b,x) ∈ s →
        ‖P (b,x) - P (a,x) - part P (a,x) (b-a)‖ ≤ L*‖b-a‖^2 := by
  obtain ⟨L,hL,hb,ht⟩ := uniform_taylor hs hv ha
  refine ⟨L,hL,?_,?_⟩
  · intro t h
    apply opNorm_le_bound _ hL
    intro u
    refine ((fderiv ℝ P t).le_opNorm _).trans ?_
    simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right (hb t h) (norm_nonneg u)
  · intro x a b ha hb
    have e := ht _ ha _ hb
    rw [norm_inl] at e
    unfold part
    rw [ContinuousLinearMap.comp_apply,inl_sub a b x]
    exact e

/-- The same ambient unit vector can be used at both points.
Its two projections are allowed to be different. -/
theorem change (hs : IsCompact s) (hv : Convex ℝ s) (ha : AnalyticOnNhd ℝ P s)
    (hr : ∀ t ∈ s, Surjective (P t)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ s, ∀ v : X, ‖v‖ ≤ 1 → ‖field P t v‖ ≤ B) ∧
      ∀ a x y, (a,x) ∈ s → (a,y) ∈ s → ∀ v : X, ‖v‖ ≤ 1 →
      ∃ w, P (a,x) w = 0 ∧ ‖w‖ ≤ 1 ∧
        ‖field P (a,y) v - (part P (a,x)).flip w‖ ≤ B*‖y-x‖ := by
  obtain ⟨B,hB,hb,hd⟩ := uniform_change hs hv (f:=field P)
    (fun t ht => analytic_field (ha t ht) (hr t ht))
  refine ⟨B,hB,?_,?_⟩
  · intro t ht v hv
    exact ((field P t).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hb t ht))
  · intro a x y hx hy v hv
    refine ⟨project (P (a,x)) v,in_kernel (hr _ hx) _,(contract (hr _ hx) v).trans hv,?_⟩
    have h := hd _ hx _ hy
    rw [norm_inr] at h
    exact ((field P (a,y) - field P (a,x)).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans h)

end MovingExceptions.Motion

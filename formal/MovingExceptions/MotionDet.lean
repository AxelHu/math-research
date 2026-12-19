import MovingExceptions.MotionField
import MovingExceptions.MotionFrames
import MovingExceptions.SpanningPairs
import MovingExceptions.SpanDet

/-! From the intrinsic span hypothesis to a nontrivial analytic
family of sums of squared minors. Only the ambient orthonormal
basis is fixed, and the parameter frame varies over a compact set. -/
noncomputable section
namespace MovingExceptions.Motion
open Strips Function Module Set
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k m : ℕ}

def tests (P : E × Y → X →L[ℝ] Target k) (t : E × Y) (z : Fin (finrank ℝ X)) :
    E →L[ℝ] Target k := field P t (stdOrthonormalBasis ℝ X z)

def score (P : E × Y → X →L[ℝ] Target k) (r : (E × (Fin m → E)) × Y) : ℝ :=
  minors (columns (fun z => coords (tests P (r.1.1,r.2) z)) r.1.2)

variable {P : E × Y → X →L[ℝ] Target k}

theorem nonneg_score (P : E × Y → X →L[ℝ] Target k) (r : (E × (Fin m → E)) × Y) :
    0 ≤ score P r := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spanning {u : Fin m → E} {t : E × Y}
    (h : directions P t (Submodule.span ℝ (range u)) = ⊤) :
    Submodule.span ℝ (range (columns (fun z => coords (tests P t z)) u)) = ⊤ := by
  let M := Submodule.span ℝ (range (columns (fun z => coords (tests P t z)) u))
  let e : Target k ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 2 ℝ _
  let N := M.comap e.toLinearMap
  let b := stdOrthonormalBasis ℝ X
  have hb : Submodule.span ℝ (range b) = ⊤ := by
    rw [← OrthonormalBasis.coe_toBasis,b.toBasis.span_eq]
  have hc (i z) : field P t (b z) (u i) ∈ N :=
    Submodule.subset_span (s:=range (columns (fun z => coords (tests P t z)) u))
      ⟨(i,z),rfl⟩
  have hn : directions P t (Submodule.span ℝ (range u)) ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,hx,rfl⟩
    have hv : x ∈ Submodule.span ℝ (range b) := by rw [hb]; trivial
    have hw := spanning_pairs (field P t) hc hv ha
    change part P t a (project (P t) x) ∈ N at hw
    rwa [fixed _ hx] at hw
  rw [h] at hn
  apply top_unique
  intro y _
  obtain ⟨p,rfl⟩ := e.surjective y
  exact hn (show p ∈ (⊤ : Submodule ℝ (Target k)) from trivial)

theorem positive {u : Fin m → E} {a : E} {x : Y}
    (h : directions P (a,x) (Submodule.span ℝ (range u)) = ⊤) :
    0 < score P ((a,u),x) := positive_of_span _ (spanning h)

theorem analytic_score {r : (E × (Fin m → E)) × Y}
    (ha : AnalyticAt ℝ P (r.1.1,r.2)) (hr : Surjective (P (r.1.1,r.2))) :
    AnalyticAt ℝ (score P) r := by
  let G := E × (Fin m → E)
  let F := G × Y
  have h₁ : AnalyticAt ℝ (fun s : F => s.1) r :=
    @ContinuousLinearMap.analyticAt ℝ _ F _ _ G _ _ (ContinuousLinearMap.fst ℝ G Y) r
  have h₂ : AnalyticAt ℝ (fun s : F => s.2) r :=
    @ContinuousLinearMap.analyticAt ℝ _ F _ _ Y _ _ (ContinuousLinearMap.snd ℝ G Y) r
  have hx : AnalyticAt ℝ (fun s : F => s.1.1) r :=
    (@ContinuousLinearMap.analyticAt ℝ _ G _ _ E _ _
      (ContinuousLinearMap.fst ℝ E (Fin m → E)) r.1).comp h₁
  have hu : AnalyticAt ℝ (fun s : F => s.1.2) r :=
    (@ContinuousLinearMap.analyticAt ℝ _ G _ _ (Fin m → E) _ _
      (ContinuousLinearMap.snd ℝ E (Fin m → E)) r.1).comp h₁
  have hd : AnalyticAt ℝ (fun s : F => field P (s.1.1,s.2)) r :=
    (analytic_field ha hr).comp (f:=fun s : F => (s.1.1,s.2)) (hx.prod h₂)
  unfold score
  apply analytic_minors
  rintro ⟨i,z⟩ j
  have hz : AnalyticAt ℝ (fun s : F => tests P (s.1.1,s.2) z) r :=
    analytic_eval hd analyticAt_const
  have hi : AnalyticAt ℝ (fun s : F => s.1.2 i) r :=
    (@ContinuousLinearMap.analyticAt ℝ _ (Fin m → E) _ _ E _ _
      (ContinuousLinearMap.proj i) r.1.2).comp (f:=fun s : F => s.1.2) hu
  exact (@ContinuousLinearMap.analyticAt ℝ _ (Target k) _ _ ℝ _ _
    (EuclideanSpace.proj j) _).comp (analytic_eval hz hi)

end MovingExceptions.Motion

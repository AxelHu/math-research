import MovingExceptions.RegularMotion
import MovingExceptions.LiftSublevel

/-! Regularity on a patch, separated from the analytic sublevel
theorem on the source. Its constants can be chosen before shrinking
the patch to the later frequency neighborhood. -/
noncomputable section
namespace MovingExceptions.Motion
open Module Metric Set Strips MeasureTheory Function
variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] {k : ℕ}

def Spans (P : E × Y → X →L[ℝ] Target k) (a : E) (x : Y) (m : ℕ) : Prop :=
  ∀ J : Submodule ℝ E, finrank ℝ J = m → ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ closedBall x ε, directions P (a,y) J = ⊤

structure Patch (P : E × Y → X →L[ℝ] Target k) (μ : Measure Y) (m : ℕ)
    (U : Set E) (V : Set Y) (A B L τ : ℝ) : Prop where
  pos : 0 < A
  bound : 0 ≤ B
  coeff : 0 ≤ L
  exponent : 0 < τ
  analytic : AnalyticOnNhd ℝ P (U ×ˢ V)
  onto : ∀ t ∈ U ×ˢ V, Surjective (P t)
  first : ∀ t ∈ U ×ˢ V, ‖part P t‖ ≤ L
  remainder : ∀ x ∈ V, ∀ a ∈ U, ∀ b ∈ U,
    ‖P (b,x)-P (a,x)-part P (a,x) (b-a)‖ ≤ L*‖b-a‖^2
  rows : ∀ t ∈ U ×ˢ V, ∀ z, ‖tests P t z‖ ≤ B
  continuation : ∀ a ∈ U, ∀ x ∈ V, ∀ y ∈ V, ∀ z,
    ∃ w, P (a,x) w = 0 ∧ ‖w‖ ≤ 1 ∧
      ‖tests P (a,y) z - (part P (a,x)).flip w‖ ≤ B*‖y-x‖
  small : ∀ b ∈ U, ∀ u ∈ frames E m, Sublevel μ V (fun y => score P ((b,u),y)) A τ

variable {P : E × Y → X →L[ℝ] Target k} {μ : Measure Y} {m : ℕ}
    {U : Set E} {V : Set Y} {A B L τ : ℝ}

theorem prepare [IsFiniteMeasure μ] (hu : IsCompact U) (hv : IsCompact V)
    (cu : Convex ℝ U) (cv : Convex ℝ V) (ha : AnalyticOnNhd ℝ P (U ×ˢ V))
    (hr : ∀ t ∈ U ×ˢ V, Surjective (P t)) (hA : 0 < A) (hτ : 0 < τ)
    {W : Set Y} (hw : V ⊆ W)
    (hs : ∀ b ∈ U, ∀ u ∈ frames E m, Sublevel μ W (fun y => score P ((b,u),y)) A τ) :
    ∃ B L : ℝ, Patch P μ m U V A B L τ := by
  obtain ⟨L,hL,h₁,h₂⟩ := taylor (hu.prod hv) (cu.prod cv) ha
  obtain ⟨B,hB,h₃,h₄⟩ := test_bounds (hu.prod hv) (cu.prod cv) ha hr
  refine ⟨B,L,hA,hB,hL,hτ,ha,hr,h₁,fun x hx a ha b hb => h₂ x a b ⟨ha,hx⟩ ⟨hb,hx⟩,
    h₃,fun a ha x hx y hy => h₄ a x y ⟨ha,hx⟩ ⟨ha,hy⟩,?_⟩
  intro b hb u hu r hr hr'
  apply le_trans _ (hs b hb u hu r hr hr')
  exact measureReal_mono fun _ h => ⟨hw h.1,h.2⟩

theorem Patch.smaller [IsFiniteMeasure μ] (h : Patch P μ m U V A B L τ)
    {U' : Set E} {V' : Set Y} (hu : U' ⊆ U) (hv : V' ⊆ V) :
    Patch P μ m U' V' A B L τ := by
  have ht := Set.prod_mono hu hv
  refine ⟨h.pos,h.bound,h.coeff,h.exponent,fun t h' => h.analytic t (ht h'),
    fun t h' => h.onto t (ht h'),fun t h' => h.first t (ht h'),
    fun x hx a ha b hb => h.remainder x (hv hx) a (hu ha) b (hu hb),
    fun t h' => h.rows t (ht h'),fun a ha x hx y hy =>
      h.continuation a (hu ha) x (hv hx) y (hv hy),?_⟩
  intro b hb u hu' r hr hr'
  apply le_trans _ (h.small b (hu hb) u hu' r hr hr')
  exact measureReal_mono fun _ h' => ⟨hv h'.1,h'.2⟩

end MovingExceptions.Motion

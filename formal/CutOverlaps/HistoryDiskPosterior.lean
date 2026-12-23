import CutOverlaps.HistoryDiskCondition

/-! The inner-map proposition with explicit error. A discrete
report may use any extra record randomness. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Disks
open Dictionary Cells Phase Ground
variable {A : Type*} {φ : A → ℂ → ℂ} {I : Set ℂ} {m s b E H F N : ℕ}
    {B : Fin s → List A} {a : List A} {J X : Type} {Y Z : Type*}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

theorem Window.posterior [Finite X] (o : Window φ I a B m b E H F)
    (μ : Measure O) [IsProbabilityMeasure μ]
    (j : O → Fin s) (x : O → X) (U S : O → List A)
    (W : X → List A) (R : X → J) (P : O → Y)
    (pos : 0 < s) (ge : m ≤ N) (fair : Route.Uniform μ j (fun u => (S u,x u)))
    (len : ∀ z, (W z ++ a).length ≤ b*m) (lab : Stable φ I a W R (E*m))
    (short : ∀ u, (encoded (U u) a (B (j u)) (W (x u)) (S u)).length ≤ H*N)
    (diam : ∀ v u, P v = P u →
      Close φ I (encoded (U v) a (B (j v)) (W (x v)) (S v))
        (encoded (U u) a (B (j u)) (W (x u)) (S u)) (period (F*N))) :
    entropy μ univ (label (R ∘ x)) (label (fun u => (P u,S u,j u))) ≤
      Dictionary.price μ x / s + feeStamp m := by
  refine o.conditioned μ j x S U S (fun _ => W) (fun _ => R) _ pos ge fair
    (fun _ => len) (fun _ => lab) short ?_ ?_
  · intro u v h
    have eq : (P v,S v,j v) = (P u,S u,j u) := h
    obtain ⟨st,jt⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    exact ⟨jt,st,st⟩
  intro u v h
  exact diam v u (Prod.mk.inj (show (P v,S v,j v) = (P u,S u,j u) from h)).1

end CutOverlaps.History.Disks

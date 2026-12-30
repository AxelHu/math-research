module

public import OrderedFibers.Power
public import OrderedFibers.RootBound

@[expose] public section

/-!
# Explicit power with the square-root compression factor
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {X J D I : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I]
  (L : J → X → D) (μ : I → Law X) (q : I → X → Circle)
  (V : X → Word X) (T : X → ℕ) (τ : ℝ)

theorem improved (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) (hv : Repairs L V)
    (hg : ∀ x, Glues L (V x) (T x)) :
    (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^
      exponent V T τ (Real.sqrt (count L)) :=
  ⟨lower _ _ _, upper V T τ _ L μ q ht hm hv hg (fun _ => count_bound _ _ _)⟩

theorem explicit (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) (hv : Repairs L V) :
    (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^
      exponent V (fun x => Stack.budget (V x).length) τ (Real.sqrt (count L)) :=
  improved L μ q V _ τ ht hm hv (fun x => budgeted (hv.1 x))

end OrderedPhases.Power.Fibers

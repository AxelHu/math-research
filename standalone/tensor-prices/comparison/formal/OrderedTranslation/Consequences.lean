module

public import OrderedTranslation.Mixed
public import OrderedPhases.Results

@[expose] public section

/-!
# Consequences of unconditional lifting

The circle-valued criteria are unconditional. The power estimates
below discharge the ordered lifting input only. They still take the
independent combinatorial gluing hypothesis and separation as arguments.
-/

namespace OrderedPhases

open Translation

section Exact

variable {X J : Type*} [Fintype X] [DecidableEq X] [Nonempty J]
  {p : ℕ} [Fact p.Prime]

theorem linear_lifts [AddCommGroup X] [Module (ZMod p) X] (A : J → X →ₗ[ZMod p] ZMod p) :
    Lifts (readout A) :=
  prime_lifts (fun j => (A j).toAddMonoidHom)

theorem prime_criterion [AddGroup X] [Fintype J] (R : J → Dual X p) :
    ∀ q : X → Circle, Factors (inputs R) q ↔ Tests (inputs R) q (depth (inputs R)) :=
  depth_criterion _ (prime_lifts R)

theorem mixed_criterion [AddGroup X] [Fintype J] {D : Type*} [Fintype D] [DecidableEq D]
    (a : J → ℕ) (ha : ∀ j, (a j).Prime)
    (R : ∀ j, Dual X (a j)) (b : ∀ j, ZMod (a j) → D)
    (hb : ∀ j, Function.Injective (b j)) :
    let L := fun j x => b j (R j x)
    ∀ q : X → Circle, Factors L q ↔ Tests L q (depth L) :=
  depth_criterion _ (mixed_lifts a ha R b hb)

end Exact

section Analytic

open Power

variable {X J : Type} [AddGroup X] [Fintype X] [DecidableEq X] [Nonempty J] [Fintype J]

theorem power_prime {p : ℕ} [Fact p.Prime] (R : J → Dual X p)
    (hs : Separates (inputs R)) (hg : Gluing (inputs R))
    {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  uniform _ _ hs (prime_lifts R) hg ht

theorem power_mixed {D : Type} [Fintype D] [DecidableEq D]
    (a : J → ℕ) (ha : ∀ j, (a j).Prime) (R : ∀ j, Dual X (a j))
    (b : ∀ j, ZMod (a j) → D) (hb : ∀ j, Function.Injective (b j))
    (hs : Separates (fun j x => b j (R j x))) (hg : Gluing (fun j x => b j (R j x)))
    {τ : ℝ} (ht : 0 < τ) : Uniform (fun j x => b j (R j x)) τ :=
  uniform _ _ hs (mixed_lifts a ha R b hb) hg ht

end Analytic
end OrderedPhases

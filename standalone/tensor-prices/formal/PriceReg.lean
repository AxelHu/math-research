module

public import PriceReg.Triangle

/-!
# Power regularization of logarithmic gauges

The map `regularization f` is the greatest power-stable minorant of f.
It is itself a gauge. In particular its exponential still satisfies the
triangle inequality on every sum allowed by the model.

The main existence theorem is `PhasePrices.Gauge.regularize`.
The concrete choice of witness is available via `regularization_gauge`,
`regularization_stable`, `regularization_le` and `regularization_eq`.
Its limit characterization is `regularization_tendsto`.
-/

@[expose] public section

namespace PhasePrices.Gauge

variable {T : Type*} [CommMonoid T] {S : Model T} {f : T → ℝ}

theorem regularization_gauge (h : Gauge S f) : Gauge S (regularization f) where
  unit := h.regularization_unit
  sub := h.regularization_sub
  mono := h.regularization_mono
  scale := h.regularization_scale
  tri := h.regularization_tri

/-- Power regularization loses no value at any point where every
positive power was already priced exactly. The zeroth power is free
by the unit axiom. -/
theorem regularize (h : Gauge S f) :
    ∃ p : T → ℝ, Gauge S p ∧ Stable p ∧ p ≤ f ∧
      ∀ x : T, (∀ n : ℕ, f (x ^ n) = n * f x) → p x = f x :=
  ⟨regularization f,h.regularization_gauge,h.regularization_stable,
    h.regularization_le,fun _ hx => h.regularization_eq hx⟩

end PhasePrices.Gauge

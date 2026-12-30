module

public import PriceLine.Relay
public import PriceLine.Sample
public import PriceLine.Variation

/-!
# Collinear group-code prices and the cubic scale on a circle

* `Separates.encode_bijective` and `Separates.traffic_eq` compute the
  two endpoint descriptions and their exact costs at a cut.
  `output_eq` implements the middle replacement on basis amplitudes.
* `Separates.phased_rank` proves unphased rank for arbitrary nonzero
  coefficients when distinct nontrivial words cannot have disjoint
  supports. `sampled_intersection` establishes this condition from
  five quadratic samples. `Separates.priced_on_line` uses the movement
  account and the sequential preparation upper bound as inputs.
* `Weyl.Rules.hidden_cubic` deduces the hidden-phase estimate from
  individual controlled gates, pair prices and movement bounds.
* `Cubic.jacobian`, `Cubic.variation` and `Cubic.event_limit` derive
  uniform local-chart estimates from the support and mixed derivative
  bounds. The construction of a smooth angular cutoff, conversion to
  global line measure, and price extension are outside these statements.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Real

section Code

variable {n : ℕ} {C : Type*} [Group C] [Finite C] {A : Fin (n+1) → Type*}
variable [∀ i, Group (A i)] [∀ i, Finite (A i)] {l : ∀ i, C →* A i}

/-- A line price is determined by the actual ranks of the cut matrices.
The two operational inputs are the endpoint protocol account and the
rank-based preparation inequality. -/
theorem Separates.priced_on_line (h : Separates l) (hi : Intersecting l)
    {φ : C → ℂ} (hφ : ∀ z, φ z ≠ 0)
    (M : ∀ j : Fin n, Matrix (front l (j.val+1)).range
      (front (Line.backward l) (n+1-(j.val+1))).range ℂ)
    (hm : ∀ j : Fin n, Realizes (left l (j.val+1)) (right l (j.val+1)) φ (M j))
    {x : Fin (n+1) → ℝ} (hx : Monotone x) {P : ℝ} {w : Fin (n+1) → ℝ}
    (hp : Account x P (log (Nat.card C)) (reports l (fromLeft x) (toRight x)) w)
    (hu : P ≤ ∑ j, edge x j * log (M j).rank) :
    P = ∑ j, edge x j * log (M j).rank := by
  have he : cutSum l (edge x) = ∑ j, edge x j * log (M j).rank :=
    sum_congr rfl fun j _ => by rw [h.phased_rank hi (hm j) hφ]
  rw [← he] at hu ⊢
  exact h.on_line hx hp hu

end Code

namespace Weyl

variable {K E : Type*} [Field K] {P : Wave K K E → ℝ}
variable {pair : K → K → ℂ} {Q : ℂ → Packet K K E → ℝ}
variable {ψ : Wave K K E} {ω : K → ℂ} {r : Fin 5 → K} {s t : K}

/-- One use of the pair along four interlaced readings bounds the price
change for the square of the middle coefficient of the whole code. -/
theorem Rules.hidden_cubic {R : ℝ} {θ : Fin 4 → ℝ}
    (h : Rules (point R ∘ θ) pair (log (Nat.card K)) P Q)
    (hω : Phases ω) (hψ : ψ ≠ 0) (hr : Function.Injective r) (hst : s ≠ t)
    (u v z : E → K)
    (hs : ∀ a b e, ψ a b e ≠ 0 →
      a = reading s (u e) (v e) (z e) ∧ b = reading t (u e) (v e) (z e))
    (hl : ∀ i c W, P (diagonal ω (fun e => c*(reading (r i) (u e) (v e) (z e))^2) W) = P W)
    (hR : 0 ≤ R) (hθ : Monotone θ) :
    |P (diagonal ω (fun e => (v e)^2) ψ) - P ψ| ≤
      R * (θ (Fin.last 3) - θ 0)^3 / 24 * log (Nat.card K) :=
  (h.hidden hω hψ hr hst u v z hs hl).trans
    (mul_le_mul_of_nonneg_right (arc_detour hR hθ) (log_natCast_nonneg _))

/-- The standard additive character, with a p-dimensional pair. -/
theorem Rules.prime_cubic {p : ℕ} [Fact p.Prime] {R : ℝ} {θ : Fin 4 → ℝ}
    {P : Wave (ZMod p) (ZMod p) E → ℝ} {Q : ℂ → Packet (ZMod p) (ZMod p) E → ℝ}
    {pair : ZMod p → ZMod p → ℂ} {ψ : Wave (ZMod p) (ZMod p) E}
    {r : Fin 5 → ZMod p} {s t : ZMod p}
    (h : Rules (point R ∘ θ) pair (log p) P Q)
    (hψ : ψ ≠ 0) (hr : Function.Injective r) (hst : s ≠ t)
    (u v z : E → ZMod p)
    (hs : ∀ a b e, ψ a b e ≠ 0 →
      a = reading s (u e) (v e) (z e) ∧ b = reading t (u e) (v e) (z e))
    (hl : ∀ i c W, P (diagonal ZMod.stdAddChar
      (fun e => c*(reading (r i) (u e) (v e) (z e))^2) W) = P W)
    (hR : 0 ≤ R) (hθ : Monotone θ) :
    |P (diagonal ZMod.stdAddChar (fun e => (v e)^2) ψ) - P ψ| ≤
      R * (θ (Fin.last 3) - θ 0)^3 / 24 * log p :=
  (h.hidden (Phases.standard p) hψ hr hst u v z hs hl).trans
    (mul_le_mul_of_nonneg_right (arc_detour hR hθ) (log_natCast_nonneg _))

/-- In the interlaced order on a line, spectator locations play no role. -/
theorem Rules.hidden_on_line {x : Fin 4 → ℝ} {Q : ℝ → Packet K K E → ℝ} {w : ℝ}
    (h : Rules x pair w P Q) (hω : Phases ω) (hψ : ψ ≠ 0)
    (hr : Function.Injective r) (hst : s ≠ t) (u v z : E → K)
    (hs : ∀ a b e, ψ a b e ≠ 0 →
      a = reading s (u e) (v e) (z e) ∧ b = reading t (u e) (v e) (z e))
    (hl : ∀ i c W, P (diagonal ω (fun e => c*(reading (r i) (u e) (v e) (z e))^2) W) = P W)
    (hx : Monotone x) :
    P (diagonal ω (fun e => (v e)^2) ψ) = P ψ := by
  have hb := h.hidden hω hψ hr hst u v z hs hl
  rw [detour_sorted hx,zero_mul] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

end Weyl

end PhasePrices.Line

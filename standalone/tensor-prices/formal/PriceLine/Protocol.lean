module

public import PriceLine.Arc
public import PriceLine.Weyl

/-!
# Pricing the four-stop protocol from individual local rules

The wave-function variables denote the two repeated control letters
and an arbitrary spectator. The two additional variables are the
retained and traveling halves of an independent pair. A pricing rule
is tested only on local translations, local phase gates, one-leg moves
and the given pair. No inequality for a completed protocol is assumed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line.Weyl

variable {A B E X : Type*} [AddCommGroup A] [PseudoMetricSpace X]

abbrev Wave (A B E : Type*) := A → B → E → ℂ
abbrev Packet (A B E : Type*) := A → B → E → A → A → ℂ

def attach (pair : A → A → ℂ) (ψ : Wave A B E) : Packet A B E :=
  fun a b e u t => ψ a b e * pair u t

def twist (χ : B → A → ℂ) (ψ : Wave A B E) : Wave A B E :=
  fun a b e => χ b a * ψ a b e

def translate (f : A → A) (W : Packet A B E) : Packet A B E :=
  fun a b e u => shift (f a) (W a b e u)

def modulate (χ : B → A → ℂ) (W : Packet A B E) : Packet A B E :=
  fun a b e u => phase (χ b) (W a b e u)

def reciprocal (χ : B → A → ℂ) : B → A → ℂ := fun b t => (χ b t)⁻¹

structure Character (χ : B → A → ℂ) : Prop where
  unit : ∀ b t, ‖χ b t‖ = 1
  add : ∀ b t a, χ b (t+a) = χ b t * χ b a

theorem Character.reciprocal {χ : B → A → ℂ} (h : Character χ) :
    Character (Weyl.reciprocal χ) where
  unit b := inverse_phase (h.unit b)
  add b t a := by rw [Weyl.reciprocal,h.add,mul_inv]; rfl

theorem Character.undo {χ : B → A → ℂ} (h : Character χ) (ψ : Wave A B E) :
    twist (Weyl.reciprocal χ) (twist χ ψ) = ψ := by
  funext a b e
  have hn : χ b a ≠ 0 := norm_ne_zero_iff.mp ((h.unit b a).symm ▸ one_ne_zero)
  exact inv_mul_cancel_left₀ hn _

theorem Character.circuit {χ : B → A → ℂ} (h : Character χ)
    (pair : A → A → ℂ) (ψ : Wave A B E) :
    modulate (Weyl.reciprocal χ) (translate (fun a => -a)
      (modulate χ (translate id (attach pair ψ)))) = attach pair (twist χ ψ) := by
  funext a b e u t
  exact with_pair χ h.unit h.add ψ pair a b e u t

/-- Q depends on the current location of the traveling half.
The two rules for controlled gates use only the locally known letter
at the corresponding stop. Values at zero can be extended constantly
because the tag rule is only needed for nonzero waves. -/
structure Rules (x : Fin 4 → X) (pair : A → A → ℂ) (w : ℝ)
    (P : Wave A B E → ℝ) (Q : X → Packet A B E → ℝ) : Prop where
  tag : ∀ y ψ, ψ ≠ 0 → Q y (attach pair ψ) = P ψ + dist (x 0) y * w
  move : ∀ y z W, Q z W ≤ Q y W + dist y z * w
  localA : ∀ i, i = 0 ∨ i = 2 → ∀ f W, Q (x i) (translate f W) = Q (x i) W
  localB : ∀ i, i = 1 ∨ i = 3 → ∀ χ, Character χ →
    ∀ W, Q (x i) (modulate χ W) = Q (x i) W

variable {x : Fin 4 → X} {pair : A → A → ℂ} {w : ℝ}
variable {P : Wave A B E → ℝ} {Q : X → Packet A B E → ℝ}
variable {χ : B → A → ℂ} {ψ : Wave A B E}

theorem Character.nonzero (hc : Character χ) (hψ : ψ ≠ 0) : twist χ ψ ≠ 0 := by
  intro he
  apply hψ
  rw [← hc.undo ψ,he]
  funext a b e
  exact mul_zero _

theorem Rules.forward (h : Rules x pair w P Q) (hc : Character χ) (hψ : ψ ≠ 0) :
    P (twist χ ψ) + span x * w ≤ P ψ + (∑ j, edge x j) * w := by
  let W₀ := attach pair ψ
  let W₁ := translate id W₀
  let W₂ := modulate χ W₁
  let W₃ := translate (fun a => -a) W₂
  have h₀ : Q (x 0) W₁ = P ψ := by
    rw [h.localA 0 (Or.inl rfl),h.tag _ _ hψ,dist_self,zero_mul,add_zero]
  have h₁ : Q (x 1) W₂ ≤ Q (x 0) W₁ + dist (x 0) (x 1) * w := by
    rw [h.localB 1 (Or.inl rfl) _ hc]
    exact h.move _ _ _
  have h₂ : Q (x 2) W₃ ≤ Q (x 1) W₂ + dist (x 1) (x 2) * w := by
    rw [h.localA 2 (Or.inr rfl)]
    exact h.move _ _ _
  have h₃ : P (twist χ ψ) + dist (x 0) (x 3) * w ≤ Q (x 2) W₃ + dist (x 2) (x 3) * w := by
    rw [← h.tag (x 3) _ (hc.nonzero hψ),← hc.circuit,
      h.localB 3 (Or.inr rfl) _ hc.reciprocal]
    exact h.move _ _ _
  rw [Fin.sum_univ_three]
  change P (twist χ ψ) + dist (x 0) (x 3) * w ≤
    P ψ + (dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 2) (x 3)) * w
  linarith only [h₀,h₁,h₂,h₃]

theorem Rules.price (h : Rules x pair w P Q) (hc : Character χ) (hψ : ψ ≠ 0) :
    |P (twist χ ψ) - P ψ| ≤ detour x * w := by
  have hb := h.forward hc.reciprocal (hc.nonzero hψ)
  rw [hc.undo] at hb
  exact pair_bound x (h.forward hc hψ) hb

theorem Rules.cubic {R : ℝ} {θ : Fin 4 → ℝ} {Q : ℂ → Packet A B E → ℝ}
    (h : Rules (point R ∘ θ) pair w P Q) (hc : Character χ) (hψ : ψ ≠ 0)
    (hR : 0 ≤ R) (hθ : Monotone θ) (hw : 0 ≤ w) :
    |P (twist χ ψ) - P ψ| ≤ R * (θ (Fin.last 3) - θ 0)^3 / 24 * w :=
  (h.price hc hψ).trans (mul_le_mul_of_nonneg_right (arc_detour hR hθ) hw)

end PhasePrices.Line.Weyl

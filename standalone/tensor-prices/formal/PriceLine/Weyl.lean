module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Four controlled operations on a traveling register

We use amplitudes. Translating a basis vector by a translates the
argument of its coefficient by -a. The two phase gates use a character
chosen by the second letter, and the two translations are controlled
by the first letter. A spectator and the retained half of the pair
are allowed throughout.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line.Weyl

variable {A : Type*} [AddCommGroup A]

def shift (a : A) (u : A → ℂ) : A → ℂ := fun t => u (t-a)

def phase (χ u : A → ℂ) : A → ℂ := fun t => χ t * u t

def travel (a : A) (χ u : A → ℂ) : A → ℂ :=
  phase (fun t => (χ t)⁻¹) (shift (-a) (phase χ (shift a u)))

theorem shift_preserves [Fintype A] (a : A) (u : A → ℂ) :
    ∑ t, ‖shift a u t‖^2 = ∑ t, ‖u t‖^2 :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

omit [AddCommGroup A] in
theorem phase_preserves [Fintype A] {χ : A → ℂ} (hχ : ∀ t, ‖χ t‖ = 1) (u : A → ℂ) :
    ∑ t, ‖phase χ u t‖^2 = ∑ t, ‖u t‖^2 := by
  simp only [phase,norm_mul,hχ,one_mul]

omit [AddCommGroup A] in
theorem inverse_phase {χ : A → ℂ} (hχ : ∀ t, ‖χ t‖ = 1) (t : A) :
    ‖(χ t)⁻¹‖ = 1 := by rw [norm_inv,hχ,inv_one]

theorem travel_eq {χ : A → ℂ} (hχ : ∀ t, ‖χ t‖ = 1)
    (ha : ∀ t a, χ (t+a) = χ t * χ a) (a : A) (u : A → ℂ) (t : A) :
    travel a χ u t = χ a * u t := by
  have hn : χ t ≠ 0 := norm_ne_zero_iff.mp ((hχ t).symm ▸ one_ne_zero)
  rw [travel,phase,shift,sub_neg_eq_add,phase,shift,add_sub_cancel_right,
    ha,mul_assoc,inv_mul_cancel_left₀ hn]

/-- Restore the entire traveling register and attach the desired phase
to each original amplitude. The state on the two extra registers may
be any fixed wave function, in particular a normalized Bell pair. -/
theorem with_pair {B E : Type*} (χ : B → A → ℂ) (hχ : ∀ b t, ‖χ b t‖ = 1)
    (ha : ∀ b t a, χ b (t+a) = χ b t * χ b a)
    (ψ : A → B → E → ℂ) (pair : A → A → ℂ)
    (a : A) (b : B) (e : E) (u t : A) :
    travel a (χ b) (fun r => ψ a b e * pair u r) t =
      (χ b a * ψ a b e) * pair u t := by
  rw [travel_eq (hχ b) (ha b),mul_assoc]

/-- Over a finite prime field use its standard additive character for ω.
The sign of the resulting exponent is +cab. -/
theorem product_phase {R : Type*} [CommRing R] {ω : R → ℂ}
    (hw : ∀ t, ‖ω t‖ = 1) (hadd : ∀ t a, ω (t+a) = ω t * ω a)
    (c a b : R) (v : R → ℂ) (t : R) :
    travel a (fun j => ω (c*b*j)) v t = ω (c*a*b) * v t := by
  rw [travel_eq (χ := fun j => ω (c*b*j)) (fun _ => hw _)
      (fun i j => by rw [mul_add,hadd]),show c*b*a = c*a*b by ring]

end PhasePrices.Line.Weyl

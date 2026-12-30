module

public import PriceAccess.Joint
public import PriceGeo.Critical

/-! The same exponent on every repetition of a list, independent of the individual phases. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Access

open OrderedPhases OrderedPhases.Power

variable {p : ℕ} [Fact p.Prime]
  {X J : Type} [AddCommGroup X] [Module (ZMod p) X]
  [Fintype X] [Fintype J] (A : J → X →ₗ[ZMod p] ZMod p)

open Real Filter Geometry

/-- The uniform-input overlap set for n copies of the entire list. -/
def repeated {I : Type} [Fintype I] [DecidableEq I] (q : I → X → Circle) (n : ℕ) :=
  outcomes A (fun _ : Fin n × I => flat X) (fun i => q i.2)

variable [Nonempty J]

theorem repeated_loss (hs : Separates (readout A)) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (q : I → X → Circle) (n : ℕ),
        ∃ b, IsGreatest (repeated A q n) b ∧ 0 < b ∧
          n * (θ * ∑ i, gap A (q i)) ≤ loss b ∧
          loss b ≤ n * ∑ i, gap A (q i) := by
  obtain ⟨θ,hθ,hu,he⟩ := joint_bounds A hs
    (show 0 < (Fintype.card X : ℝ)⁻¹ by positivity)
  refine ⟨θ,hθ,hu,?_⟩
  intro I _ _ q n
  obtain ⟨b,hb,hp,h₁,h₂⟩ := he (Fin n × I) (fun _ => flat X)
    (fun i => q i.2) (fun _ _ => le_rfl)
  refine ⟨b,hb,hp,?_⟩
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  rw [mul_left_comm] at h₁
  exact ⟨h₁,h₂⟩

/-- The overlap hypothesis is stated for actual products of local
contractions. For each positive conditional test amplitude u an
attainable overlap must be at least u^d. There is no assumed
power decay for these contractions. -/
def Tested {I : Type} [Fintype I] [DecidableEq I] (φ : I → X → Circle)
    (d n m : ℕ) (e : Fin m → ℝ) (t : ℝ) (r s : ℕ) : Prop :=
  ∃ L : Fin r → ℂ, exp (-(n*t)) ≤ ‖∑ i, L i‖ ∧
    ∀ i, 0 < ‖L i‖ → ∃ (y c : Fin m → ℝ) (f : Fin s → ℂ),
      (∀ k, ‖L i‖^2 ≤ y k) ∧
      (∀ k, y k * (exp (c k))^2 ≤ exp (n * e k - 2*(n*t))) ∧
      ‖L i‖ ≤ exp (∑ k, c k) * ‖∑ j, f j‖ ∧
      ∀ j, 0 < ‖f j‖ → ∃ p u : ℝ, 0 < p ∧ 0 < u ∧
        ‖f j‖ = √p * u ∧ (∃ b ∈ repeated A φ n, u ^ d ≤ b) ∧
        p ^ m * u ^ (2*(m-1)) ≤ ∏ k, y k

/-- Charging all phases by the local energy bounds, also when the
exponential decay comes only after gluing and the table has a
polynomial number of rows and columns. -/
theorem critical_charge (hs : Separates (readout A)) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (φ : I → X → Circle)
        (d m a b : ℕ) (e : Fin m → ℝ) (t : ℝ),
        0 < d → 1 ≤ m →
        (∀ᶠ n : ℕ in atTop, Tested A φ d n m e t (n^a) (n^b)) →
        (θ / d) * (∑ i, gap A (φ i)) ≤ m * ((∑ i, e i)/2) := by
  obtain ⟨θ,hθ,h₁,h⟩ := repeated_loss A hs
  refine ⟨θ,hθ,h₁,?_⟩
  intro I _ _ φ d m a b e t hd hm hh
  apply critical (t := t) hm a b
  filter_upwards [hh] with n hn
  obtain ⟨β,hβ,hp,hb,_⟩ := h I φ n
  obtain ⟨L,hL,hT⟩ := hn
  refine ⟨L,hL,?_⟩
  intro i hi
  obtain ⟨y,c,f,hy,hc,hf,hU⟩ := hT i hi
  refine ⟨y,c,f,hy,hc,hf,?_⟩
  intro j hj
  obtain ⟨z,u,hz,hu,he,⟨B,hB,hB'⟩,hj'⟩ := hU j hj
  refine ⟨z,u,hz,hu,he,?_,hj'⟩
  have hl := log_le_log (pow_pos hu d) (hB'.trans (hβ.2 hB))
  rw [log_pow] at hl
  rw [← log_le_iff_le_exp hu,div_mul_eq_mul_div,← mul_div_assoc,← neg_div,
    le_div_iff₀ (Nat.cast_pos.mpr hd),mul_comm]
  unfold loss at hb
  linarith only [hl,hb]

end PhasePrices.Access

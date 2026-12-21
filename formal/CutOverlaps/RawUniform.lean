import CutOverlaps.SlotStage

/-! Uniform independent replacement as in the count form of the
geometric section estimate. The exponent c₀ is in bits. -/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts DependentOverlaps.Reveal
namespace CutOverlaps.Slots

variable {A ι : Type*} [Fintype A]

def fair (A : Type*) [Fintype A] (ℓ : ℕ) : Word A ℓ → ℝ :=
  fun _ => ((Fintype.card A : ℝ)^ℓ)⁻¹

def attenuation (c₀ : ℝ) := Real.exp (-(c₀ * Real.log 2))

theorem attenuation_pow (c₀ : ℝ) (m : ℕ) :
    attenuation c₀ ^ m = (2:ℝ)^(-c₀ * m) := by
  rw [attenuation,←Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

theorem fair_tested_iff [DecidableEq ι] {ℓ : ℕ} (E : Finset (ι → Word A ℓ))
    (marked : Finset ι) (c₀ : ℝ) :
    Tested E marked (fair A ℓ) (attenuation c₀) ↔
      ∀ t ⊆ marked, ∀ x,
        ((fiber E t x).card : ℝ) / ((Fintype.card A:ℝ)^ℓ)^t.card ≤ (2:ℝ)^(-c₀ * t.card) := by
  simp only [Tested,attenuation_pow,fair,Finset.prod_const,Finset.sum_const,
    nsmul_eq_mul,inv_pow,div_eq_mul_inv]

variable [Nonempty A]

theorem fair_pos {ℓ : ℕ} (a : Word A ℓ) : 0 < fair A ℓ a :=
  inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

theorem fair_sum (ℓ : ℕ) : ∑ a, fair A ℓ a = 1 := by
  have h : (0:ℝ) < (Fintype.card A:ℝ)^ℓ := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  simp only [fair,Finset.sum_const,Finset.card_univ,Word,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,mul_inv_cancel₀ h.ne']

variable {M : Type*} [Monoid M] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Process A} {f : A → M} {S ε c₀ : ℝ} {ℓ : ℕ}

theorem uniform_selection (hp : p.Positive) (hℓ : 0 < ℓ) (h₀ : 0 < c₀)
    (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j)) (hε : 0 < ε)
    (geometry : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ d : Ends p (selected p b k R) ε η,
        Comparisons f S d (fair A ℓ) (attenuation c₀)) :
    rateOf f p ≤ S := by
  have below : attenuation c₀ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos h₀ log_two_pos))
  exact from_selection hp hℓ fair_pos (fair_sum ℓ) (Real.exp_pos _).le below
    b k R hδ hm mass hε geometry

end CutOverlaps.Slots

module
public import PriceFrame.Plan

@[expose] public section

/-!
# Charging punctured slots back to the original bands

The deleted deficit of a single slot is at most four times the
squared sup error. The joint budget for deletions and information
sets allows us to pay this loss without enlarging the rank coefficient.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

def slope (W : Type*) [Fintype W] (d : ℕ) : ℝ :=
  d + Real.exp 1 ^ 2 * (Fintype.card W : ℝ)

theorem cost_le_slope (W : Type*) [Nonempty W] [Fintype W] (d : ℕ) :
    costRate ≤ slope W d := by
  have hc : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty W›
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h : (1 : ℝ) ≤ Real.exp 1 ^ 2 * (Fintype.card W : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) hc
  unfold costRate slope
  linarith [rate_pos, Nat.cast_nonneg (α := ℝ) d]

theorem charge {k r m : ℕ} {x y ε C : ℝ}
    (hb : k + 2 * r ≤ 4 * m) (hc : costRate ≤ C)
    (he : y ≤ x + k * (2 * ε) ^ 2) :
    2 * C * r * ε ^ 2 - costRate / 4 * x ≤
      4 * C * m * ε ^ 2 - costRate / 4 * y := by
  have hr : (k : ℝ) + 2 * r ≤ 4 * m := by exact_mod_cast hb
  have hp : 0 ≤ C := costRate_pos.le.trans hc
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ costRate / 4 by
    exact div_nonneg costRate_pos.le (by norm_num))
  have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ k * ε ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hr (show 0 ≤ C * ε ^ 2 by positivity)
  linarith only [h1,h2,h3]

variable {I F : Type} {J W : Type*} [LinearOrder I] [Fintype I] [Field F]
    [LinearOrder J] [AddCommGroup W] [Fintype W]
    {t : I → J} {A : Finset J} (a b : I → W → ℂ) {ε : J → ℝ}
    (ha : ∀ i, t i ∈ A → Close (a i) (ε (t i)))
    (hb : ∀ i, t i ∈ A → Close (b i) (ε (t i)))

include ha hb in
lemma deleted_deficit (Q : ∀ j, Finset (band t j)) {j : J} (hj : j ∈ A) :
    ∑ i ∈ band t j, deficit (a i) (b i) ≤
      ∑ i, deficit (retained Q a j i) (retained Q b j i) +
        ((Q j)ᶜ.card : ℝ) * (2 * ε j) ^ 2 := by
  let f (i : band t j) := deficit (a i.val) (b i.val)
  have h : ∑ i ∈ (Q j)ᶜ, f i ≤ ∑ _i ∈ (Q j)ᶜ, (2 * ε j) ^ 2 :=
    sum_le_sum fun i _ => (deficit_bounds (close_band a ha hj i) (close_band b hb hj i)).2.2
  rw [sum_const, nsmul_eq_mul] at h
  rw [sum_subtype (band t j) (fun _ => Iff.rfl), ← sum_add_sum_compl (Q j)]
  rw [sum_subtype (Q j) (fun _ => Iff.rfl)]
  exact add_le_add le_rfl h

include ha hb in
theorem exponent_le [Fintype J] (M : (Matrix I I F)ˣ) (d : ℕ) :
    let P := plan M t A
    let Q := kept P
    ∑ j, ((2 * d + 2 * Real.exp 1 ^ 2 * (Fintype.card W : ℝ)) *
        (P j).left.card * ε j ^ 2 -
        costRate / 4 * ∑ i, deficit (retained Q a j i) (retained Q b j i)) ≤
      ∑ j ∈ A, (4 * slope W d * errRank M (through t j) * ε j ^ 2 -
        costRate / 4 * ∑ i ∈ band t j, deficit (a i) (b i)) := by
  intro P Q
  calc
    _ = ∑ j ∈ A, ((2 * d + 2 * Real.exp 1 ^ 2 * (Fintype.card W : ℝ)) *
        (P j).left.card * ε j ^ 2 -
        costRate / 4 * ∑ i, deficit (retained Q a j i) (retained Q b j i)) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hn : ∀ i, i ∉ Q j := by simp [Q, P, blank M t A hj]
      let _ : IsEmpty (Q j) := ⟨fun i => hn _ i.property⟩
      rw [show (P j).left.card = 0 from unused_size M t A hj, sum_of_isEmpty]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [show (2 * d + 2 * Real.exp 1 ^ 2 * (Fintype.card W : ℝ)) =
        2 * slope W d by unfold slope; ring]
      exact charge (price_size M t A hj) (cost_le_slope W d) (deleted_deficit a b ha hb Q hj)

end
end PhasePrices.Frame

import RestrictionMoments.Spacing

/-!
# Choosing separated indices while controlling the binned Fourier cost
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable {I : Type*} [Fintype I] [Fintype E]
    {A B : Finset ℝ} {x : E → Space J} {a W : E → ℝ} {b c : I → ℝ}
    {v : ℝ} {q : ℕ}

def layerPower (u : J → B) (x : E → Space J) (a : E → ℝ) (c : I → ℝ)
    (W : E → ℝ) (b : I → ℝ) (v : ℝ) :=
  realPowerSum (shifted (fun z : E × I => x z.1) (layerOffset a c) (sample u))
    (layerWeight W b) (v+1)

theorem layer_lower (u : J → B) (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i)
    (hv : 0 < v) :
    (∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) ≤ layerPower u x a c W b v := by
  have hn (z : E × I) : 0 ≤ layerWeight W b z := mul_nonneg (hW _) (hb _)
  unfold layerPower
  rw [realPowerSum_succ hn _ hv, ← layer_diagonal hW hb]
  refine sum_le_sum fun i _ => ?_
  rw [Real.rpow_add_of_nonneg (hn i) hv.le zero_le_one, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn i) (mass_ge hn _ i) hv.le) (hn i)

/-- Choose group sizes for the sharp lower limit on all initial segments. -/
theorem packet_choice (a : E → ℝ) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hA : 0 < A.card) (hx : Function.Injective x)
    (hg : ∀ e j, x e j ∈ A) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i)
    (hT : 0 < (∑ e, W e) * ∑ i, b i) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    ∃ u : J → B, Spaced G u ∧ layerPower u x a c W b v ≤
      2 * (binConstant A.card q v *
        ((∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
          ((∑ e, W e) * ∑ i, b i) * (((∑ e, W e) * ∑ i, b i) / B.card)^v)) := by
  refine select_spaced G hG (fun u => layerPower u x a c W b v) ?_ ?_
  · intro u
    exact sum_nonneg fun r _ => Real.rpow_nonneg
      (sum_nonneg fun z _ => mul_nonneg (hW _) (hb _)) _
  · rw [← mul_assoc]
    exact layer_bound a (lt_of_le_of_lt (Nat.zero_le _) hG) hA hx hg hc hW hb hT hv hq

/-- Choose all groups for the first moment construction, preserving the
coefficient one in front of the old diagonal contribution. -/
theorem first_choice (a : E → ℝ) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hx : Function.Injective x) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i) (hv : 0 < v) :
    ∃ u : J → B, Spaced G u ∧ layerPower u x a c W b v ≤
      (∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
        2 * (((∑ e, W e) * ∑ i, b i) * cost ((∑ e, W e) * ∑ i, b i) B.card v) := by
  let T := (∑ e, W e) * ∑ i, b i
  let D := (∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1))
  let F := fun u : J → B => layerPower u x a c W b v - D
  have hs : ∑ u, F u ≤ (Fintype.card (J → B) : ℝ) * (T * cost T B.card v) := by
    have h := layer_excess a (lt_of_le_of_lt (Nat.zero_le _) hG) hx hc hW hb hv
    unfold F
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_le_iff_le_add,
      ← mul_add, add_comm _ D]
    exact h
  obtain ⟨u, hu, he⟩ := select_spaced G hG F
    (fun u => sub_nonneg.mpr (layer_lower u hW hb hv)) hs
  exact ⟨u, hu, (sub_le_iff_le_add'.mp he)⟩

end
end RestrictionMoments

module
public import RankTransport.Toggle

/-!
# An exact Hellinger optimizer on the binary cube
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def descending (P : (I → Bool) → ℝ) :=
  ∀ i x, x i = true → P x ≤ P (toggle i x)

def tilted (b s w : I → ℝ) (x : I → Bool) := raw b s w x / rawTotal b s w

lemma binary_descending (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hh : ∀ i, s i ≤ 1 / 2) :
    descending (binary s) := by
  intro i x h
  refine prod_le_prod₀ (fun j _ => letter_nonneg _ (hs j) (by linarith [hh j]) _) ?_
  intro j _
  by_cases hj : j = i
  · subst j
    simp [toggle_same,h,letter]
    linarith [hh i]
  rw [toggle_other _ _ _ hj]

lemma raw_descending (b s w : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hh : ∀ i, s i ≤ 1 / 2)
    (hw : 0 ≤ w) : descending (raw b s w) := by
  intro i x h
  have hs1 (j) : s j ≤ 1 := by linarith [hh j]
  by_cases hx : allowed b x
  · have hi : b i ≠ 0 := fun hi => Bool.false_ne_true ((hx i hi).symm.trans h)
    have he := toggle_weight w i x
    simp only [h,Bool.not_true,bit, Bool.false_eq_true, ↓reduceIte, mul_zero,
      mul_one,add_zero] at he
    have hwt : weight w (toggle i x) ≤ weight w x := by
      rw [he]
      exact le_add_of_nonneg_right (hw i)
    simp only [raw,restricted, allowed_toggle b i hi, ite_eq_left hx]
    exact mul_le_mul (binary_descending s hs hh i x h)
      (pow_le_pow_left₀ (inv_pos.mpr (weight_pos hw x)).le
        (inv_anti₀ (weight_pos hw _) hwt) 2) (sq_nonneg _) (binary_nn _ hs hs1 _)
  exact le_trans (le_of_eq (by simp [raw,restricted,hx])) (raw_nn b s w hs hs1 _)

lemma tilted_affinity (b s w : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1)
    (hw : 0 ≤ w) :
    affinity (tilted b s w) (binary s) = response b s w / √(rawTotal b s w) := by
  unfold affinity response
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  have he : raw b s w x * binary s x = (restricted b s x * (weight w x)⁻¹) ^ 2 := by
    unfold raw restricted
    split <;> ring
  rw [tilted,div_mul_eq_mul_div,he,Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (restricted_nn _ _ hs hs1 _) (inv_pos.mpr (weight_pos hw _)).le)]

/-- Hard zeros are implemented by restriction before tilting. In particular
the same finite-dimensional minimum statement holds on the boundary. -/
theorem optimal_binary (b s : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : ∀ i, b i < s i)
    (hh : ∀ i, s i ≤ 1 / 2) :
    ∃ w, 0 ≤ w ∧ (∀ v, 0 ≤ v → objective b s w ≤ objective b s v) ∧
      (∀ x, 0 ≤ tilted b s w x) ∧ (∑ x, tilted b s w x) = 1 ∧
      (∀ i, meanBit (tilted b s w) id i = b i) ∧ descending (tilted b s w) ∧
      (affinity (tilted b s w) (binary s)) ^ 2 = objective b s w := by
  have hs (i) := (hb i).trans (hbs i).le
  have hs1 (i) : s i < 1 := by linarith [hh i]
  obtain ⟨w,hw,hm⟩ := exists_tilt b s hb hs hs1
  have ht := raw_pos b s w hs hs1
  have hn := raw_nn b s w hs (fun j => (hs1 j).le)
  refine ⟨w, hw, hm, fun x => div_nonneg (hn x) ht.le, ?_, ?_, ?_, ?_⟩
  · unfold tilted
    rw [← sum_div]
    exact div_self ht.ne'
  · intro i
    simp only [meanBit,tilted,div_mul_eq_mul_div, ← sum_div]
    exact (div_eq_iff ht.ne').mpr (calibrated b s w hb hbs hs1 hw hm i)
  · exact fun i x hi => div_le_div_of_nonneg_right (raw_descending b s w hs hh hw i x hi) ht.le
  rw [tilted_affinity b s w hs (fun j => (hs1 j).le) hw,div_pow, Real.sq_sqrt ht.le,
    objective, optimum_normalization b s w hw hm, div_eq_iff ht.ne']
  ring

end
end PhasePrices.RankTransport

import FibreEntropy.Information
import Mathlib.Data.Fintype.BigOperators

/-!
# Packing many copies of a word in a finite window

The word and a translated position together identify the pair of indices.
Product weights therefore give a lower bound for the total information
in the labels of the word. No distribution on the indices is needed.
-/

open Real Finset

namespace SparseReturns
noncomputable section

variable {U V W A J : Type*} [Fintype U] [Fintype V] [Fintype W]
    [Fintype A] [Fintype J]

theorem sum_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → κ} (inj : Function.Injective f) {b : κ → ℝ}
    (hb : ∀ y, 0 ≤ b y) : ∑ x, b (f x) ≤ ∑ y, b y := by
  classical
  rw [← Finset.sum_image inj.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg hb

/-- A letter is charged its information relative to the reference law. -/
def cost (w : A → ℝ) (a : A) : ℝ := -log (w a)

omit [Fintype A] in
theorem cost_nonneg {w : A → ℝ} (ha : 0 < w a) (hb : w a ≤ 1) : 0 ≤ cost w a :=
  neg_nonneg.mpr (Real.log_nonpos ha.le hb)

theorem packed_weight {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a, w a = 1) {c : U → J → A} {p : U → V → W}
    (hp : Function.Injective (fun r : U × V => (p r.1 r.2, c r.1))) :
    (∑ r : U × V, ∏ j, w (c r.1 j)) ≤ Fintype.card W := by
  classical
  let b : W × (J → A) → ℝ := fun z => ∏ j, w (z.2 j)
  have hb : ∀ z, 0 ≤ b z := fun z =>
    Finset.prod_nonneg (fun _ _ => hw _)
  have ht : ∑ f : J → A, ∏ j, w (f j) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : J => A) (fun _ a => w a)]
    simp [hs]
  refine (sum_injective hp hb).trans ?_
  unfold b
  rw [Fintype.sum_prod_type]
  simp [ht]

theorem packed_information [Nonempty V]
    {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    {c : U → J → A} {p : U → V → W}
    (hp : Function.Injective (fun r : U × V => (p r.1 r.2, c r.1)))
    (hc : ∀ u j, 0 < w (c u j))
    {R : ℝ} (hR : 0 < R)
    (hbound : R * Fintype.card W ≤ (Fintype.card U : ℝ) * Fintype.card V) :
    (Fintype.card U : ℝ) * log R ≤ ∑ u, ∑ j, cost w (c u j) := by
  let b : U × V → ℝ := fun r => ∏ j, w (c r.1 j)
  have hsum : ∑ r, b r ≤ Fintype.card W := packed_weight hw hs hp
  have hi : ∀ r : U × V, log R - ∑ j, cost w (c r.1 j) ≤ R*b r - 1 := by
    intro r
    have hb : 0 < b r := Finset.prod_pos fun _ _ => hc _ _
    have h := Real.log_le_sub_one_of_pos (mul_pos hR hb)
    rw [Real.log_mul hR.ne' hb.ne'] at h
    unfold b at h ⊢
    rw [Real.log_prod (fun j _ => (hc r.1 j).ne')] at h
    simpa only [cost, Finset.sum_neg_distrib, sub_neg_eq_add] using h
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun r _ => hi r
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at htotal
  have hs' := (mul_le_mul_of_nonneg_left hsum hR.le).trans hbound
  have hcard : ∑ _r : U × V, (1 : ℝ) =
      (Fintype.card U : ℝ)*Fintype.card V := by simp
  rw [hcard] at htotal
  have he := sub_nonpos.mp (htotal.trans (sub_nonpos.mpr hs'))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := V)) : (0:ℝ) < _)
  rwa [mul_left_comm (Fintype.card V : ℝ)]

end
end SparseReturns

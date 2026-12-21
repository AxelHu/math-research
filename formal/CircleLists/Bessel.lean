import CircleLists.Test

/-! Weighted Bessel estimate for any family of admissible Gram forms. -/

noncomputable section
open Finset
namespace CircleLists

variable {I X Y : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem absorb {m a u : ℝ} (hm : 0 < m) (hu : 8 * u ≤ a ^ 2)
    (h : (m * a)^2 ≤ 4 * (m + u * m^2)) : m * a ^ 2 ≤ 8 := by
  apply le_of_mul_le_mul_left _ hm
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg m)
  linarith only [hu', h]

/-- Pairwise line testing suffices for a list bound with no loss from
the possible concentration of the unit functions. -/
theorem weighted_bessel [Nonempty I]
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {K : X × Y → I → I → ℝ} {a u : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hmatch : agrees K V) (hdiag : ∀ z i, K z i i = 1)
    (hpos : ∀ z t, 0 ≤ form (K z) t)
    (ha : 0 < a) (hu : 0 ≤ u) (hu' : 8 * u ≤ a ^ 2)
    (ht : ∀ i j, i ≠ j → LineBound w v (difference P K i j) u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (h : ∀ i, a ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
    (Fintype.card I : ℝ) * a ^ 2 ≤ 8 := by
  classical
  have hwv (z : X × Y) : 0 ≤ product w v z := mul_nonneg (hw _) (hv _)
  have hd (z : X × Y) : 0 < product (density f) (density g) z :=
    mul_pos (density_pos _ _) (density_pos _ _)
  have hm' : ∑ z, product w v z * product (density f) (density g) z ≤ 4 := by
    rw [product_sum]
    have hgf : 0 ≤ ∑ y, v y * density g y :=
      sum_nonneg fun y _ => mul_nonneg (hv _) (density_pos _ _).le
    have he := mul_le_mul (density_mass f w hm hf) (density_mass g v hn hg)
      hgf (by norm_num)
    linarith only [he]
  have lo : ((Fintype.card I : ℝ) * a) ^ 2 ≤
      4 * ∑ i, ∑ j, entry w v P K f g i j :=
    lower _ hwv hd hm' hV hmatch hpos ha h
  let A (i j : I) :=
    Real.sqrt (energy w (pair f i j)) * Real.sqrt (energy v (pair g i j))
  have hupper (i j : I) :
      entry w v P K f g i j ≤ (if i = j then 1 else 0) + u * A i j := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hA : 0 ≤ A i i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact (diag w v P K f g hw hv i (hP i) (fun z => hdiag z i) (hf i) (hg i)).trans
        (le_add_of_nonneg_right (mul_nonneg hu hA))
    · rw [if_neg hij, zero_add]
      exact offdiag w v P K f g i j (ht i j hij)
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine absorb hcard hu' (lo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then 1 else 0) + u * A i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hupper i j
    _ = (Fintype.card I : ℝ) + u * ∑ i, ∑ j, A i j := by
      simp [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (common_weights w hw hm v hv hn f g) hu) _
end CircleLists

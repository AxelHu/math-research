import CircleLists.Fibre

/-! The diagonal block and off-diagonal error are treated separately.
Only the block sum can be compared to its unweighted counterpart. -/
noncomputable section
open Finset
namespace CircleLists

variable {I X Y : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem fibre_cap
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {m : I → ℕ}
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∑ i, energy w (f i) ≤ (Fintype.card I : ℝ))
    (hg : ∀ i, energy v (g i) ≤ 1) (ho : orthogonalOn w m f) :
    ∑ i, ∑ j, entry w v P (fun _ => sameCell m) f g i j ≤ (Fintype.card I : ℝ) := by
  have hp (z : X × Y) : 0 ≤ product w v z := mul_nonneg (hw _) (hv _)
  have hd (z : X × Y) : 1 ≤ product (density f) (density g) z :=
    one_le_mul_of_one_le_of_one_le (one_le_density _ _) (one_le_density _ _)
  have h := cell_drop m (test P f g) hp hd
  rw [fibre_raw w v P m f g hP he ho] at h
  exact h.trans ((sum_le_sum fun i _ =>
    mul_le_of_le_one_right (energy_nonneg hw _) (hg i)).trans hf)

theorem total_bessel [Nonempty I]
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {K : X × Y → I → I → ℝ} {m : I → ℕ} {a u : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (hV : ∀ z, ‖V z‖ ≤ 1)
    (hmatch : agrees K V) (hdiag : ∀ z i j, m i = m j → K z i j = 1)
    (hpos : ∀ z t, 0 ≤ form (K z) t)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ht : ∀ i j, m i ≠ m j → LineBound w v (difference P K i j) u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∑ i, energy w (f i) ≤ (Fintype.card I : ℝ))
    (hg : ∀ i, energy v (g i) ≤ 1) (ho : orthogonalOn w m f)
    (h : a ≤ ∑ i, ∑ z, product w v z * (test P f g i z * V z).re) :
    a ^ 2 ≤ 4 * ((Fintype.card I : ℝ) + u * (Fintype.card I : ℝ) ^ 2) := by
  have hwv (z : X × Y) : 0 ≤ product w v z := mul_nonneg (hw _) (hv _)
  have hd (z : X × Y) : 0 < product (density f) (density g) z :=
    mul_pos (density_pos _ _) (density_pos _ _)
  have hm' : ∑ z, product w v z * product (density f) (density g) z ≤ 4 := by
    rw [product_sum]
    have hgf : 0 ≤ ∑ y, v y * density g y :=
      sum_nonneg fun y _ => mul_nonneg (hv _) (density_pos _ _).le
    have hab := mul_le_mul (density_total f w hm hf) (density_mass g v hn hg)
      hgf (by norm_num)
    linarith only [hab]
  have lo : a ^ 2 ≤ 4 * ∑ i, ∑ j, entry w v P K f g i j :=
    lower_total _ hwv hd hm' hV hmatch hpos ha h
  let D := entry w v P (fun _ => sameCell m) f g
  let A (i j : I) :=
    Real.sqrt (energy w (pair f i j)) * Real.sqrt (energy v (pair g i j))
  have hupper (i j : I) : entry w v P K f g i j ≤ D i j + u * A i j := by
    by_cases hij : m i = m j
    · have hA : 0 ≤ A i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have heq : entry w v P K f g i j = D i j := by
        simp only [D, entry, sameCell, if_pos hij, hdiag _ i j hij]
      exact heq.le.trans (le_add_of_nonneg_right (mul_nonneg hu hA))
    · have hz : D i j = 0 := by simp [D, entry, sameCell, hij]
      rw [hz, zero_add]
      exact offdiag w v P K f g i j (ht i j hij)
  refine lo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ i, ∑ j, (D i j + u * A i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hupper i j
    _ = (∑ i, ∑ j, D i j) + u * ∑ i, ∑ j, A i j := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (fibre_cap hw hv hP he f g hf hg ho) (mul_le_mul_of_nonneg_left
      (common_weights w hw hm v hv hn f g) hu)
end CircleLists

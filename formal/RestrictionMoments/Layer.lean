import RestrictionMoments.AffineBins

/-!
# Affine bounds with all translates of an older spectrum
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable {I : Type*} [Fintype I] [Fintype E]
    {A B : Finset ℝ} {x : E → Space J} {a W : E → ℝ} {b c : I → ℝ}
    {v : ℝ} {q : ℕ}

def layerWeight (W : E → ℝ) (b : I → ℝ) (z : E × I) := W z.1 * b z.2

def layerOffset (a : E → ℝ) (c : I → ℝ) (z : E × I) := a z.1 + c z.2

theorem layer_total (W : E → ℝ) (b : I → ℝ) :
    ∑ z, layerWeight W b z = (∑ e, W e) * ∑ i, b i := by
  rw [Fintype.sum_prod_type]
  simp_rw [layerWeight, ← mul_sum, ← sum_mul]

theorem layer_diagonal (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i) (d : ℝ) :
    ∑ z, layerWeight W b z ^ d = (∑ e, W e ^ d) * ∑ i, b i ^ d := by
  rw [Fintype.sum_prod_type]
  simp_rw [layerWeight, Real.mul_rpow (hW _) (hb _), ← mul_sum, ← sum_mul]

omit [Fintype J] [Fintype I] [Fintype E] in
theorem layer_distinct (a : E → ℝ) (hx : Function.Injective x) (hc : Function.Injective c)
    (i j : E × I) (he : x i.1 = x j.1) (ha : layerOffset a c i = layerOffset a c j) :
    i = j := by
  have h := hx he
  unfold layerOffset at ha
  rw [h] at ha
  exact Prod.ext h (hc (add_left_cancel ha))

/-- The second term pays for the entire old energy, the first for its actual
distribution over coefficient sizes. The old offsets need only be distinct. -/
theorem layer_bound (a : E → ℝ)
    (hB : 0 < B.card) (hA : 0 < A.card) (hx : Function.Injective x)
    (hg : ∀ e j, x e j ∈ A) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i)
    (hT : 0 < (∑ e, W e) * ∑ i, b i) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    (∑ u : J → B, realPowerSum
      (shifted (fun z : E × I => x z.1) (layerOffset a c) (sample u))
      (layerWeight W b) (v+1)) ≤
    (Fintype.card (J → B) : ℝ) * binConstant A.card q v *
      ((∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
        ((∑ e, W e) * ∑ i, b i) * (((∑ e, W e) * ∑ i, b i) / B.card)^v) := by
  let T := (∑ e, W e) * ∑ i, b i
  have hn (z : E × I) : 0 ≤ layerWeight W b z := mul_nonneg (hW _) (hb _)
  have p : Table A (fun z : E × I => x z.1) (layerOffset a c) (layerWeight W b) T T := by
    refine ⟨hA, layer_distinct a hx hc, fun z => hg z.1, hn, ?_, hT.le,
      (layer_total W b).le, hT.le⟩
    intro z
    rw [show T = ∑ i, layerWeight W b i from (layer_total W b).symm]
    exact single_le_sum (f := layerWeight W b) (fun i _ => hn i) (mem_univ z)
  rw [← layer_diagonal hW hb]
  exact p.real_bound hB hT hv hq

theorem layer_excess (a : E → ℝ)
    (hB : 0 < B.card) (hx : Function.Injective x) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i) (hv : 0 < v) :
    (∑ u : J → B, realPowerSum
      (shifted (fun z : E × I => x z.1) (layerOffset a c) (sample u))
      (layerWeight W b) (v+1)) ≤
    (Fintype.card (J → B) : ℝ) *
      ((∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
        ((∑ e, W e) * ∑ i, b i) * cost ((∑ e, W e) * ∑ i, b i) B.card v) := by
  rw [← layer_diagonal hW hb, ← layer_total W b]
  exact low_degree hB (layer_distinct a hx hc) (fun i => mul_nonneg (hW _) (hb _)) hv

end
end RestrictionMoments

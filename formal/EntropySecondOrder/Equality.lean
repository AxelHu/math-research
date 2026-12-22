import EntropySecondOrder.Rigidity
import EntropySecondOrder.VarianceBound
import EntropySecondOrder.FractionalBound

/-!
# All equality cases for c greater than 63 and positive total entropy

Below the first breakpoint this is the shifted-power equality theorem.
Above it the ratio comparison forces every active factor to have full
entropy. The endpoint inequality needs no equality characterization.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

include D in
theorem same_equality {c : ℝ} (hc : 63 < c) (hh : 0 < H)
    (hd : ∀ j, Differentiable ℝ (D.part j).M)
    (hb : sumPower w L 63 ≤ splice 63 (exp H)) :
    sumPower w L c = splice c (exp H) ↔
      (∑ j, w j * (exp (L j)-1)^2) = (exp H - 1)^2 := by
  rcases le_or_gt (exp H) 63 with h|h
  · have he (j) := splice_low (((exp_le_exp.mpr (D.part_le j)).trans h).trans hc.le)
    simp_rw [sumPower,he,splice_low (h.trans hc.le)]
  have hc' : 1 < c := by linarith
  have hw := power_on_active (H := H) hc' D.weight (fun j => profile_nonnegative (D.part j))
  refine Iff.trans ?_ (D.equality hh hd).symm
  constructor
  · intro he
    have ht (j : J) (hj : 0 < w j) (hl : 0 < L j) : L j = H :=
      (D.part_le j).eq_or_lt.resolve_right
        (fun hj' => he.not_lt (below_strict D hc h hb j hj hl hj'))
    rw [hw ht] at he
    refine ⟨?_,ht⟩
    apply mul_right_cancel₀ (splice_pos hc' (one_lt_exp_iff.mpr hh)).ne'
    rw [he,one_mul]
  · rintro ⟨ht,hl⟩
    rw [hw hl,ht,one_mul]

section Variance
open EntropyIncrements.Gauss.Factors
universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {F : J → Factor.{u} G} {j₀ : J}

theorem variance_splice_eq_iff (h : Criterion F j₀ w) {c : ℝ} (hc : 63 < c)
    (hh : 0 < (F j₀).H) :
    ((∑ j, w j * splice c (exp (F j).L)) = splice c (exp (F j₀).H)) ↔
      RealData.activeWeight w (fun j => (F j).L) = 1 ∧
      ∀ j, 0 < w j → 0 < (F j).L → (F j).terminal := by
  obtain ⟨A,hA⟩ := h.realization.2
  exact (same_equality A hc hh hA (variance_splice h le_rfl)).trans (h.power_eq_iff hh)

end Variance

section Product
variable {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {v : ∀ i, Ω i → ℝ} (X : ∀ i, Ω i → G)

variable (hw : ∀ i x, 0 < v i x) (hs : ∀ i, HasSum (v i) 1)
    (he : ∀ i, Summable (fun x => v i x * (-log (v i x))))
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)

include hw hs he hlam hpack

theorem fractional_splice_eq_iff {c : ℝ} (hc : 63 < c) (hh : 0 < subsetEntropy v X univ) :
    ((∑ j, lam j * splice c (exp (subsetEntropy v X (block j)))) =
      splice c (exp (subsetEntropy v X univ))) ↔
      RealData.activeWeight lam (fun j => subsetEntropy v X (block j)) = 1 ∧
      ∀ j, 0 < lam j → 0 < subsetEntropy v X (block j) →
        ∀ i ∉ block j, ∀ a b, X i a = X i b := by
  obtain ⟨A,_,hA⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact (same_equality A hc hh (fun j => (hA j).differentiable_one)
    (fractional_splice X hw hs he block lam hlam hpack le_rfl)).trans
      (fractional_power_eq_iff X hw hs he block lam hlam hpack hh)

end Product
end EntropySecondOrder

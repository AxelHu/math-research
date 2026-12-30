module

public import FourLower.Defect

@[expose] public section

/-!
# Arbitrary joint input laws

Averaging the shifted tests gives the uniform value. The shift can
always be absorbed into the local functions. Thus uniform input
minimizes the complex optimum over all probability laws.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis FourGame
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] [Fintype X]
    (A B R S : X →+ W)

def weightFactor (μ : X → ℝ) (x : X) : ℂ := (Fintype.card X : ℂ) * (μ x : ℂ)

def weighted (μ : X → ℝ) (Q : X → ℂ) (x : X) : ℂ := weightFactor μ x * Q x

theorem weighted_bias (μ : X → ℝ) (Q : X → ℂ) (a b r s : W → ℂ) :
    bias A B R S (weighted μ Q) a b r s =
      ‖∑ x, (μ x : ℂ) * (a (A x) * (Q x * (b (B x) * (r (R x) * s (S x)))))‖ := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [bias,Fintype.expect_eq_sum_div_card]
  congr 1
  rw [div_eq_iff hn,sum_mul]
  apply sum_congr rfl
  intro x _
  unfold weighted weightFactor
  ring

omit [AddCommGroup X] in
theorem weighted_real (μ : X → ℝ) {Q : X → ℂ} (hs : Signs Q) (x : X) :
    conj (weighted μ Q x) = weighted μ Q x := by
  simp only [weighted,weightFactor,map_mul,Complex.conj_natCast,Complex.conj_ofReal,hs.real]

theorem weightFactor_mean {μ : X → ℝ} (hm : ∑ x, μ x = 1) : (𝔼 x, weightFactor μ x) = 1 := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Fintype.expect_eq_sum_div_card]
  simp only [weightFactor,← mul_sum,← Complex.ofReal_sum,hm,Complex.ofReal_one,mul_one,div_self hn]

theorem average_shift {μ : X → ℝ} (hm : ∑ x, μ x = 1) (f : X → ℂ) :
    (𝔼 x, f x) = 𝔼 t, 𝔼 x, weightFactor μ x * f (x+t) := by
  rw [expect_comm]
  have he (x : X) : (𝔼 t, f (x+t)) = 𝔼 t, f t := by
    simp only [add_comm x]
    exact mean_shift f _
  simp only [← mul_expect,he,← expect_mul,weightFactor_mean hm,one_mul]

variable {A B R S} {q : X → Angle}

theorem shifted_test (h : LocalDefect A B R S q) (μ : X → ℝ)
    {a b r s : W → ℂ} (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s)
    (t : X) :
    ‖𝔼 x, weightFactor μ x * (a (A (x+t)) * (cis (q (x+t)) *
      (b (B (x+t)) * (r (R (x+t)) * s (S (x+t))))))‖ ≤
        complexBias A B R S (weighted μ (cis ∘ q)) := by
  let tr := fun (L : X →+ W) (z : W) => z + L t
  have he := ((h.shift t).weight (weightFactor μ)).invariant
  refine le_trans ?_ ((le_complex _ _ _ _ _ (ha.comp (tr A)) (hb.comp (tr B))
    (hr.comp (tr R)) (hs.comp (tr S))).trans_eq he.symm)
  apply le_of_eq
  unfold bias
  congr 1
  apply expect_congr rfl
  intro x _
  simp only [Function.comp_apply,tr,map_add]
  ring

theorem uniform_minimal (h : LocalDefect A B R S q) {μ : X → ℝ} (hm : ∑ x, μ x = 1) :
    complexBias A B R S (cis ∘ q) ≤ complexBias A B R S (weighted μ (cis ∘ q)) := by
  apply complex_le
  intro a b r s ha hb hr hs
  rw [bias,average_shift hm]
  exact (norm_mean_le _).trans (expect_le univ_nonempty fun t _ => shifted_test h μ ha hb hr hs t)

omit [Fintype X] [AddCommGroup X] in
theorem repeated_phase {I : Type*} [Fintype I] (f : X → Angle) :
    repeated I (cis ∘ f) = cis ∘ (fun x : I → X => ∑ i, f (x i)) := by
  funext x
  change _ = cis (∑ i, f (x i))
  rw [cis, FourCircle.exp_sum]
  exact (map_prod Circle.coeHom (fun i => (f (x i)).toCircle) univ).symm

theorem arbitrary_law (h : LocalDefect A B R S q)
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {μ : (I → X) → ℝ} (hm : ∑ x, μ x = 1) :
    complexBias A B R S (cis ∘ q) ≤
      complexBias (copies I A) (copies I B) (copies I R) (copies I S)
        (weighted μ (repeated I (cis ∘ q))) := by
  rw [← h.repeated_exact I,repeated_phase]
  exact uniform_minimal (h.copies_defect I) hm

end FourLower

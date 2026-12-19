import MultiplicativeConvolutions.CompactSubsystemCoding
import MultiplicativeConvolutions.BernoulliPrefixLaw
import Mathlib.Tactic

/-! The nontrivial spare coin is real: a nonconstant affine coding has
two letters with different fixed points. Exchanging their order leaves
the signed contraction and word probability unchanged while changing
the translation. -/
noncomputable section
namespace MultiplicativeConvolutions.SpareFixedPointExchange
open Set Filter Topology Metric MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw

variable {m : ℕ} {E : Set ℝ}

def fixedPoint (b r : ℝ) : ℝ := b/(1-r)

theorem affine_fixedPoint {b r : ℝ} (hr : r≠1) :
    b+r*fixedPoint b r=fixedPoint b r := by
  unfold fixedPoint
  field_simp [sub_ne_zero.mpr hr.symm]
  ring

theorem reversed_pair_distinct {b₁ b₂ r₁ r₂ : ℝ} (h₁ : r₁≠1) (h₂ : r₂≠1)
    (h : fixedPoint b₁ r₁≠fixedPoint b₂ r₂) : b₁+r₁*b₂≠b₂+r₂*b₁ := by
  intro he
  apply h
  unfold fixedPoint
  apply (div_eq_div_iff (sub_ne_zero.mpr h₁.symm) (sub_ne_zero.mpr h₂.symm)).mpr
  nlinarith only [he]

theorem code_common_fixedPoint (C : CodingData E m) (p : ℝ) (hf : ∀ j,(C.S j).map p=p)
    (w : ℕ→Fin m) :
    C.code w=p := by
  have H (n : ℕ) (v : ℕ→Fin m) : wordMap C.S n v p=p := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [wordMap,ih,hf]
  have hi (n : ℕ) : dist (wordMap C.S n w C.center) p≤C.β^n*dist C.center p := by
    have J := prefix_dist_upper C.S C.β_nonneg C.ratio_bounds n w C.center p
    rwa [H] at J
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one C.β_nonneg C.β_lt_one).mul_const (dist C.center p)
  rw [zero_mul] at hPow
  have hT : Tendsto (fun n=>dist (wordMap C.S n w C.center) p) atTop (𝓝 0) :=
    squeeze_zero (fun _=>dist_nonneg) hi hPow
  exact dist_eq_zero.mp (tendsto_nhds_unique ((C.prefix_tendsto w).dist tendsto_const_nhds) hT)

theorem two_letters_with_distinct_reversal (C : CodingData E m) (b r : Fin m→ℝ)
    (hAff : ∀ j x,(C.S j).map x=b j+r j*x) (hR : ∀ j,r j≠1)
    (w v : ℕ→Fin m) (hCode : C.code w≠C.code v) :
    ∃ i j : Fin m,r i*r j=r j*r i ∧ b i+r i*b j≠b j+r j*b i := by
  by_contra! H
  let p := fixedPoint (b (w 0)) (r (w 0))
  have hP (j : Fin m) : fixedPoint (b j) (r j)=p := by
    by_contra hn
    exact (reversed_pair_distinct (hR j) (hR (w 0)) hn) (H j (w 0) (mul_comm _ _))
  have hFix (j : Fin m) : (C.S j).map p=p := by
    rw [hAff,←hP j]
    exact affine_fixedPoint (hR j)
  exact hCode ((code_common_fixedPoint C p hFix w).trans (code_common_fixedPoint C p hFix v).symm)

theorem reversed_pair_wordMass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (i j : Fin m) (w : List (Fin m)) :
    wordMass μ (i::j::w)=wordMass μ (j::i::w) := by
  simp only [wordMass,List.map_cons,List.prod_cons]
  ac_rfl

end MultiplicativeConvolutions.SpareFixedPointExchange

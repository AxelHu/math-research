module

public import PriceLine.Sandwich
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A cubic detour bound for actual points on a circle

The angle list is lifted and monotone. We first use the exact chord
identity for a complex exponential, then estimate the sum of all short
chords by the length of the arc. No approximation of the ambient
metric or limiting argument is used.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset

def point (R t : ℝ) : ℂ := R * Complex.exp (Complex.I * t)

theorem chord {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    dist (point R a) (point R b) = R * |2 * Real.sin ((b-a)/2)| := by
  have he : point R b - point R a =
      (R : ℂ) * Complex.exp (Complex.I * a) *
        (Complex.exp (Complex.I * ((b-a : ℝ) : ℂ)) - 1) := by
    rw [point,point,mul_sub,mul_one,mul_assoc,← Complex.exp_add,← mul_add,
      Complex.ofReal_sub,add_sub_cancel]
  rw [dist_comm,dist_eq_norm,he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hR,Complex.norm_exp_I_mul_ofReal,mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]

theorem chord_le {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    dist (point R a) (point R b) ≤ R * dist a b := by
  rw [chord hR,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),dist_comm a b,Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hR
  have h := Real.abs_sin_le_abs (x := (b-a)/2)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith only [h]

theorem arc_minus_chord {s : ℝ} (hs : 0 ≤ s) :
    s - 2 * Real.sin (s/2) ≤ s^3/24 := by
  linarith only [Real.sin_ge_sub_cube (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2))]

variable {n : ℕ} {R : ℝ} {θ : Fin (n+1) → ℝ}

theorem arc_detour (hR : 0 ≤ R) (hθ : Monotone θ) :
    detour (point R ∘ θ) ≤ R * (θ (Fin.last n) - θ 0)^3 / 24 := by
  have hs : 0 ≤ θ (Fin.last n) - θ 0 := sub_nonneg.mpr (hθ (Fin.zero_le _))
  have hsum : ∑ j, edge (point R ∘ θ) j ≤ R * (θ (Fin.last n) - θ 0) := by
    have he := detour_sorted hθ
    rw [detour,sub_eq_zero,span,dist_comm,Real.dist_eq,abs_of_nonneg hs] at he
    rw [← he,mul_sum]
    exact sum_le_sum fun _ _ => chord_le hR _ _
  have hd : R * (2 * Real.sin ((θ (Fin.last n) - θ 0)/2)) ≤ span (point R ∘ θ) := by
    rw [span,Function.comp_apply,Function.comp_apply,chord hR]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hR
  unfold detour
  linarith only [hsum,hd,mul_le_mul_of_nonneg_left (arc_minus_chord hs) hR]

section Prices

variable {X : Type*} [PseudoMetricSpace X]

/-- Transfer an independent endpoint pair in both directed comparisons.
This applies in particular to the four operations of the Weyl protocol. -/
theorem pair_bound (x : Fin (n+1) → X) {P Q w : ℝ}
    (hf : Q + span x * w ≤ P + (∑ j, edge x j) * w)
    (hb : P + span x * w ≤ Q + (∑ j, edge x j) * w) :
    |Q-P| ≤ detour x * w := by
  rw [abs_le,detour,sub_mul]
  constructor <;> linarith only [hf,hb]

/-- The two-copy price identity from a stabilizer reduction is supplied
as the doubled lower bound. The sum of middle label log dimensions is
at most twice the sum of the original site log dimensions. -/
theorem doubled_bound (x : Fin (n+1) → X) {P S H : ℝ} {w : Fin (n+1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i ≤ 2 * H)
    (hl : 2 * S - detour x * H - relayLoss x w ≤ 2 * P) (hu : P ≤ S) :
    0 ≤ S-P ∧ S-P ≤ detour x * H := by
  refine ⟨sub_nonneg.mpr hu,?_⟩
  linarith only [hl,relayLoss_le x hw,mul_le_mul_of_nonneg_left hw' (detour_nonneg x)]

end Prices

theorem pair_cubic (hR : 0 ≤ R) (hθ : Monotone θ) {P Q : ℝ} (p : ℕ)
    (hf : Q + span (point R ∘ θ) * Real.log p ≤
      P + (∑ j, edge (point R ∘ θ) j) * Real.log p)
    (hb : P + span (point R ∘ θ) * Real.log p ≤
      Q + (∑ j, edge (point R ∘ θ) j) * Real.log p) :
    |Q-P| ≤ R * (θ (Fin.last n) - θ 0)^3 / 24 * Real.log p :=
  (pair_bound _ hf hb).trans (mul_le_mul_of_nonneg_right (arc_detour hR hθ)
    (Real.log_natCast_nonneg _))

end PhasePrices.Line

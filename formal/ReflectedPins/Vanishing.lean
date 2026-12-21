import ReflectedPins.Threshold

/-! Quantitative normalization. The error divided by n is bounded by a constant times the square root of E/n. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def costFactor (p q C r : ℝ) := floorCost p q C r+2
def lossFactor (p q C r : ℝ) :=
  costFactor p q C r+C*(1+(C+1+costFactor p q C r)/rate p q)
def testFactor (p q C r : ℝ) :=
  2*lossFactor p q C r+2*C+(6+3*C)

namespace Rows

variable {n : ℕ} {p q E s t C r δ : ℝ} (R : Rows n p q E)
include R

theorem threshold_decay (g : Gain p q C r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : E ≤ δ^2*n) :
    thresholdCost n p q E C r ≤ testFactor p q C r*(δ*n) := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have h : E ≤ δ*n :=
    he.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hδ' hδ.le] : δ^2 ≤ δ) hn)
  have hh := R.size.trans h
  have hs : √(n*E) ≤ δ*n :=
    sqrt_le_iff.mpr ⟨zero_le_one.trans hh,by linarith only [mul_le_mul_of_nonneg_left he hn]⟩
  have hb : blockCost n p q E C r ≤ costFactor p q C r*(δ*n) := by
    unfold blockCost costFactor
    linarith only [h,mul_le_mul_of_nonneg_left hs (R.floor_nn g)]
  have hc : (C+E+blockCost n p q E C r)/rate p q ≤
      (C+1+costFactor p q C r)/rate p q*(δ*n) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [hb,h,mul_le_mul_of_nonneg_left hh g.charge]) g.pos.le
  have hw : chargeCost n p q E C r ≤ lossFactor p q C r*(δ*n) := by
    unfold chargeCost lossFactor
    linarith only [hb,mul_le_mul_of_nonneg_left (add_le_add hh hc) g.charge]
  unfold thresholdCost testFactor
  linarith only [hw,mul_le_mul_of_nonneg_left hh g.charge,h,
    mul_le_mul_of_nonneg_left h g.charge]

end Rows

/-- This is an error-controlled row input, not an assumption about
convergence of the active times or about the largest deficit. -/
def Arbitrary (p q s t C r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E),
    E ≤ ε*n ∧ R.Gap C r ∧ Nonempty (R.Joint s t)

theorem limiting {p q s t C r : ℝ} (g : Gain p q C r)
    (ht : p/2 ≤ t) (P : Arbitrary p q s t C r) :
    critical (p+1) s t C ≤ 0 := by
  by_contra! hh
  let A := |testFactor p q C r|+1
  have hp : 0 < A := by unfold A; positivity
  let δ := min 1 (critical (p+1) s t C/(2*A))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hd : δ ≤ critical (p+1) s t C/(2*A) := min_le_right _ _
  obtain ⟨n,E,R,he,hc,⟨T⟩⟩ := P _ (pow_pos hδ 2)
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_right (R.pos.trans_le he) (sq_nonneg _)
  have he' := (T.finite_threshold ht g hc).trans (R.threshold_decay g hδ (min_le_left _ _) he)
  have h : critical (p+1) s t C ≤ testFactor p q C r*δ :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact he') hn
  have hl : testFactor p q C r ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [h,hh,(le_div_iff₀ (by positivity : 0 < 2*A)).mp hd,
    mul_le_mul_of_nonneg_right hl hδ.le]

end ReflectedPins

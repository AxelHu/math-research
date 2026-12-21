import CutOverlaps.SpreadLoss

/-! Fixed physical shifts. At level n the coordinate
label is floor of two to the n times the shifted
coordinate. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Dictionary.Dyadic

structure Chart (E K : Type*) [PseudoMetricSpace E] where
  atCoord : K → E → ℝ
  C : ℝ
  nn : 0 ≤ C
  diameter : ∀ x y r, 0 ≤ r → (∀ k, |atCoord k x - atCoord k y| ≤ r) →
    dist x y ≤ C*r

namespace Chart

variable {E K : Type*} [PseudoMetricSpace E] (b : Chart E K)

def shifted (θ : K → ℝ) : Dyadic E (K → ℤ) where
  cell := fun n x k => Phase.digit n (-θ k) (b.atCoord k x)
  D := b.C
  nn := b.nn
  finer := by
    intro n x y eq
    exact funext fun k => Phase.nested (Nat.le_succ n) (congrFun eq k)
  small := by
    intro n x y eq
    have close := b.diameter x y (Phase.period n) (Phase.period_pos n).le
      (fun k => Phase.close (congrFun eq k))
    refine (mul_le_mul_of_nonneg_left close (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
    rw [mul_left_comm,Phase.period,Components.tolerance_nat,←mul_pow,
      show (2:ℝ) * (1/2) = 1 by norm_num,one_pow,mul_one]

theorem label (θ : K → ℝ) (n : ℕ) (x : E) (k : K) :
    (b.shifted θ).cell n x k = ⌊(2:ℝ)^n * (b.atCoord k x - θ k)⌋ := by
  change Phase.digit n (-θ k) (b.atCoord k x) = _
  rw [Phase.digit,Phase.period,Components.tolerance_nat,one_div,inv_pow,div_inv_eq_mul,
    mul_comm,sub_eq_add_neg]

def three (θ : K → Fin 3) := b.shifted (fun k => ((θ k).val:ℝ)/3)

variable [Fintype K]

def ordinary := dispersion b.three

theorem ordinary_bound (p : Law E) (h : ℤ) :
    b.ordinary p h ≤ (Fintype.card (K → Fin 3):ℝ)*b.C := by
  refine (uniform b.three p h).trans_eq ?_
  simp only [width,three,shifted,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem ordinary_budget (p : Law E) (T : Finset ℤ) :
    ∑ h ∈ T, b.ordinary p h ≤ 2*((Fintype.card (K → Fin 3):ℝ)*b.C)*p.information := by
  refine (budget b.three p T).trans_eq ?_
  simp only [width,three,shifted,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Chart
end CutOverlaps.Dictionary.Dyadic

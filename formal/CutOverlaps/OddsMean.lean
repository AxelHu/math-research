import CutOverlaps.OddsBinary

/-! On a sum cell use the product of the two marginal
square-root odds, or the reciprocal product. This gives
a direct entropy estimate without a decoding hypothesis. -/

noncomputable section
namespace CutOverlaps.Dictionary.Odds

def root (M z : ℝ) := Real.sqrt ((M-z)/z)

theorem reciprocal {M z : ℝ} (pos : 0 < z) (low : z < M) :
    root M z * root M (M-z) = 1 := by
  unfold root
  have h := sub_pos.mpr low
  rw [sub_sub_cancel,←Real.sqrt_mul (div_nonneg h.le pos.le),
    show (M-z)/z * (z/(M-z)) = 1 by field_simp,Real.sqrt_one]

theorem basic {a b p q : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (recip : 0 < a → 0 < b → p*q=1) :
    a*(bits a - bits (a+b)) + b*(bits b - bits (a+b)) ≤ 4*(a*p+b*q) := by
  have cheap : 0 ≤ 4*(a*p+b*q) := by positivity
  rcases pa.eq_or_lt with ea|ha
  · simpa [←ea] using cheap
  rcases pb.eq_or_lt with eb|hb
  · simpa [←eb] using cheap
  have h : 2*Real.sqrt (a*b) ≤ a*p+b*q := by
    have eq : a*p*(b*q) = a*b := by
      rw [show a*p*(b*q) = a*b*(p*q) by ring,recip ha hb,mul_one]
    rw [←eq,Real.sqrt_mul (by positivity)]
    nlinarith only [sq_nonneg (Real.sqrt (a*p) - Real.sqrt (b*q)),
      Real.sq_sqrt (by positivity : 0 ≤ a*p),Real.sq_sqrt (by positivity : 0 ≤ b*q)]
  linarith only [row ha.le hb.le,h]

theorem price {a b M u v : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ua : a ≤ u) (va : a ≤ v) (ub : b ≤ M-u) (vb : b ≤ M-v) :
    a*(bits a - bits (a+b)) + b*(bits b - bits (a+b)) ≤
      4*(a*(root M u*root M v)+b*(root M (M-u)*root M (M-v))) := by
  refine basic pa pb (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  intro h k
  rw [mul_mul_mul_comm,reciprocal (h.trans_le ua) (by linarith only [k,ub]),
    reciprocal (h.trans_le va) (by linarith only [k,vb]),one_mul]

end CutOverlaps.Dictionary.Odds

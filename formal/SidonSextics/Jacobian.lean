import SidonSextics.Triple

/-! Effective sixth-power version of the archimedean estimate in Lemma 5.1. -/

noncomputable section
namespace SidonSextics.Coeff
variable (f : Coeff)
variable {P Q R S : ℝ}

private theorem combine {J M : ℝ} (p : 0 < P) (m : 0 ≤ M) (r : 0 < R)
    (a : P^5 ≤ 112 * R^6) (b : M * R^5 ≤ 3584 * P^2 * J) :
    M^6 * P^13 ≤ 3584^6 * 112^5 * J^6 := by
  have hb := pow_le_pow_left₀ (mul_nonneg m (pow_nonneg r.le 5)) b 6
  have ha := pow_le_pow_left₀ (pow_nonneg p.le 5) a 5
  apply le_of_mul_le_mul_left _ (show 0 < P^12 by positivity)
  calc
    P^12 * (M^6 * P^13) = M^6 * (P^5)^5 := by ring
    _ ≤ M^6 * (112 * R^6)^5 := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 112^5 * (M * R^5)^6 := by ring
    _ ≤ 112^5 * (3584 * P^2 * J)^6 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = P^12 * (3584^6 * 112^5 * J^6) := by ring

theorem collision_jacobian (tail : f.start ≤ S) (sr : S < R) (rq : R ≤ Q)
    (gap : 1 ≤ P - Q) (e : f.val P - f.val Q = f.val R - f.val S) :
    |P + S - Q - R|^6 * P^13 ≤
      3584^6 * 112^5 * (f.D R - f.D S - f.D P + f.D Q)^6 := by
  have qp : Q < P := by linarith
  have sq := zero_lt_one.trans_le (f.start_one.trans tail)
  have r := sq.trans sr
  have rp := rq.trans qp.le
  have p := r.trans_le rp
  have l := f.lower_increment ((tail.trans sr.le).trans rq) qp
  have q := f.lower_increment tail sr
  refine combine p (abs_nonneg _) r ?_ ?_
  · have a := (f.increment tail sr).2
    have b := mul_le_mul_of_nonneg_left gap (show 0 ≤ P^5 by positivity)
    have c := mul_nonneg (show 0 ≤ R^5 by positivity) sq.le
    linarith
  · have diff : |P + S - Q - R| ≤ (P - Q) + (R - S) := by
      rw [abs_le]
      constructor <;> linarith
    have b := mul_le_mul_of_nonneg_right diff (show 0 ≤ R^5 by positivity)
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le rp 5)
      (sub_nonneg.mpr qp.le)
    linarith [f.derivative_gap tail sr rq gap e]

end SidonSextics.Coeff

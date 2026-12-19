import QuadraticRank.Endpoint

/-! Numerical conclusion of the simultaneous-relation incidence lemma. -/

namespace QuadraticRank.Incidence

variable {n m l t p h θ s δ ρ R c : ℝ}

theorem two_maps (hm : 1 ≤ m) (hn : l ≤ n) (hp : 2*p ≤ m)
    (cost : ρ = m*n - m*(m-1)/2 - h)
    (stratum : δ ≤ m*(n+l-m) - 2*h + p)
    (incidence : 2*ρ - δ + s ≤ R) :
    s < R := by
  linarith only [hm,hp,cost,stratum,incidence,
    mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hn)]

/-- One rank stratum suffices. The lower bound on the codimension R
comes from projection of the incidence to the chosen relation. -/
theorem many_maps (hc : 3 ≤ c) (hm : 1 ≤ m) (hl : m ≤ l) (hn : l ≤ n)
    (hθ : 2*n*θ = 2*n-l+1)
    (hs : 2*s ≤ m*(2*l-m-1))
    (ht : 0 ≤ t) (htm : t ≤ m)
    (hj : 4*h ≤ 2*t*(n-m) + (m-t)^2) (hp : 2*p ≤ m)
    (cost : ρ = m*n - m*(m-1)/2 - h)
    (stratum : δ ≤ m*(n+l-m) - 2*h + p)
    (incidence : c*ρ - δ + s ≤ R) :
    c*θ*s < R := by
  have hm' : 0 < m := by linarith
  have hn' := hm'.trans_le (hl.trans hn)
  have gap : m / 2 < ρ - θ*s := by
    rw [cost]
    exact strict_gap hm hl hn hθ hs ht htm hj
  have slope : (2*θ - 1)*s < m*(n-l+1) := by
    have hsn : s < m*n := by
      linarith only [hs, mul_le_mul_of_nonneg_left hn hm'.le,
        mul_pos hm' (show 0 < m+1 by linarith)]
    apply lt_of_mul_lt_mul_left _ hn'.le
    have pos : 0 < n-l+1 := by linarith
    have hmul := congrArg (fun y : ℝ => y*s) hθ
    linarith only [hmul,mul_lt_mul_of_pos_left hsn pos]
  have gains : p < (c-2)*(ρ-θ*s) := by
    calc
      p ≤ m / 2 := by linarith
      _ < ρ-θ*s := gap
      _ ≤ (c-2)*(ρ-θ*s) := le_mul_of_one_le_left (by linarith) (by linarith)
  linarith only [gains,slope,cost,stratum,incidence]

end QuadraticRank.Incidence

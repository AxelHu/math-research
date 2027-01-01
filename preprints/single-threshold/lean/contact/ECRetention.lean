import ECDigits

/-! # Retention at a moving height and the two parts of the density -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


variable {ι : Type*} [Fintype ι]

/-- A good finite block can be followed by a good tail at the cost of
adding their logarithmic allowances. This also works for subwords crossing
the junction. -/
theorem join {P Q X Y : ℝ} {n m : ℕ} (r : ℝ)
    (hp : P ≤ exp (X-r*n)) (hq : Q ≤ exp (Y-r*m))
    (hp0 : 0 ≤ P) (hq0 : 0 ≤ Q) :
    P*Q ≤ exp (X+Y-r*((n+m:ℕ):ℝ)) := by
  apply (mul_le_mul hp hq hq0 (hp0.trans hp)).trans
  rw [← exp_add,Nat.cast_add]
  apply le_of_eq
  congr 1
  ring

/-- A finite decomposition of the concentration bound. The two pieces
are allowed to be large on the same atom. -/
lemma high {g h M : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hm : 0 < M) :
    (if 2*M < g+h then g+h else 0) ≤ g^2/M + 2*h := by
  split
  · by_cases h' : g ≤ M
    · have ht : 0 ≤ g^2/M := by positivity
      linarith
    have ht : g ≤ g^2/M := by
      rw [le_div_iff₀ hm]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h') hg]
    linarith
  positivity

theorem high_mass (g h w : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (hw : ∀ i, 0 ≤ w i) {M G H : ℝ} (hm : 0 < M)
    (hs : (∑ i, w i * (g i)^2) ≤ G) (ht : (∑ i, w i*h i) ≤ H) :
    ∑ i, w i * (if 2*M < g i+h i then g i+h i else 0) ≤ G/M + 2*H := by
  calc
    _ ≤ ∑ i, w i * ((g i)^2/M + 2*h i) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (high (hg i) (hh i) hm) (hw i)
    _ = (∑ i, w i*(g i)^2)/M + 2*(∑ i, w i*h i) := by
      rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hs hm.le) (by linarith only [ht])

/-- A single retention budget for all killing heights. The extra factor at
a high continuation is absorbed by the negative exponential in the energy. -/
theorem retained {L Y K c r : ℝ} (hy : 0 ≤ Y) (hr : c*r ≤ 1/2) :
    exp (L-Y) * exp (c*(K+r*Y)) ≤ exp (c*K+L) * exp (-Y/2) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hr hy]

/-- Finite occupation budget with independent nonnegative costs. -/
theorem budget (a z : ι → ℝ) {L K c r B : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, 0 ≤ z i) (hr : c*r ≤ 1/2)
    (hs : (∑ i, a i*exp (-z i/2)) ≤ B) :
    ∑ i, a i*(exp (L-z i)*exp (c*(K+r*z i))) ≤ exp (c*K+L)*B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (exp_pos (c*K+L)).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (exp (c*K+L))]
  exact mul_le_mul_of_nonneg_left (retained (hz i) hr) (ha i)

end ContactLaw
end

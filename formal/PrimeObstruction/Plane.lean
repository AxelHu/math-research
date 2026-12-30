import PrimeObstruction.Transverse
import PrimeObstruction.Difference

/-! # The projective sum and the endpoint of the telescoping identity -/

namespace PrimeObstruction

open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The hypotheses after taking the linear coefficient along each line. -/
structure PlaneLaws (B : Point p → Pairing p) : Prop where
  weight : ∀ u v, Weight p (p-2) (fun w => B w u v)
  transverse : ∀ w u v, B w u (rayD w v) = B w v (rayD w u)

namespace PlaneLaws

variable {B : Point p → Pairing p}

lemma standard_sum (hp : 2 < p) (h : PlaneLaws B) (u : Values p) (j : ℕ) :
    lineSum (fun w => B w u (standard w j)) = 0 := by
  have e := (((h.weight u (mon p (j-1))).fst).sub
    (h.weight u (mon p j)).snd).scale (j : ZMod p)
  rw [show p-2+1 = p-1 by omega] at e
  simpa only [standard, map_smul, map_sub, smul_eq_mul] using e.projective

lemma test_sum (hp : 2 < p) (h : PlaneLaws B) (u : Values p)
    {j : ℕ} (hj : j ∈ Ico 1 p) :
    lineSum (fun w => B w u (rayD w (test p j))) =
      ∑ b : ZMod p, b^(p-j) * B (1,b) u 1 := by
  simp only [rayD_test hp _ hj, map_add, map_smul, smul_eq_mul, lineSum_add,
    standard_sum hp h, zero_add]
  simp [lineSum, test, zero_pow (show j ≠ 0 from by have := mem_Ico.mp hj; omega)]

def contribution (B : Point p → Pairing p) (j : ℕ) : ZMod p :=
  ∑ b : ZMod p, b^j * B (1,b) (test p j) 1

lemma symmetric (hp : 2 < p) (h : PlaneLaws B) {j : ℕ} (hj : j ∈ Ico 1 p) :
    contribution B j = contribution B (p-j) := by
  have ha := mem_Ico.mp hj
  have hb : p-j ∈ Ico 1 p := mem_Ico.mpr (by omega)
  have he := congrArg lineSum (funext fun w => h.transverse w (test p j) (test p (p-j)))
  rw [test_sum hp h _ hb, test_sum hp h _ hj, show p-(p-j) = j by omega] at he
  exact he

lemma weighted_sum (hp : 2 < p) (h : PlaneLaws B) :
    ∑ j ∈ Ico 1 p, (j : ZMod p)⁻¹ * contribution B j = 0 := by
  let f := fun j : ℕ => (j : ZMod p)⁻¹ * contribution B j
  have he := mirror_sum f
  have hr : ∀ j ∈ Ico 1 p, f (p-j) = -f j := by
    intro j hj
    dsimp [f]
    rw [Nat.cast_sub (mem_Ico.mp hj).2.le, ← h.symmetric hp hj]
    simp
  rw [sum_congr rfl hr, sum_neg_distrib] at he
  apply mul_left_cancel₀ (two_ne hp)
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp he.symm

lemma individual (hp : 2 < p) (h : PlaneLaws B) (b : ZMod p)
    {j : ℕ} (hj : j ∈ Ico 1 p) :
    (j : ZMod p)⁻¹ * (b^j * B (1,b) (test p j) 1) =
      (b^j * B (1,b) (first p) (mon p (j-1))
        - b^(j+1) * B (1,b) (first p) (mon p j)) +
          (j : ZMod p)⁻¹ * (b * B (1,b) (first p) 1) := by
  have e := h.transverse (1,b) (first p) (test p j)
  rw [rayD_first hp, rayD_test hp _ hj] at e
  simp only [one_smul, standard, map_smul, map_sub, map_add, test, one_pow,
    one_mul, smul_eq_mul] at e
  have h₁ : b^j * b^(p-j) = b := by
    rw [← pow_add, Nat.add_sub_of_le (mem_Ico.mp hj).2.le, ZMod.pow_card]
  have h₂ := inv_mul_cancel₀ (cast_ne_zero hj)
  rw [← e, pow_succ]
  linear_combination (norm := ring)
    (b^j * (B (1,b) (first p) (mon p (j-1)) -
              b * B (1,b) (first p) (mon p j))) * h₂ +
      ((j : ZMod p)⁻¹ * B (1,b) (first p) 1) * h₁

lemma telescoping (hp : 2 < p) (h : PlaneLaws B) (b : ZMod p) :
    ∑ j ∈ Ico 1 p, (j : ZMod p)⁻¹ * (b^j * B (1,b) (test p j) 1) =
      b * B (1,b) (first p) (mon p 0 - mon p (p-1)) := by
  let f : ℕ → ZMod p := fun j => b^j * B (1,b) (first p) (mon p (j-1))
  have e : ∀ j ∈ Ico 1 p, (j : ZMod p)⁻¹ * (b^j * B (1,b) (test p j) 1) =
      -(f (j+1) - f j) + (j : ZMod p)⁻¹ * (b * B (1,b) (first p) 1) := by
    intro j hj
    rw [individual hp h b hj, neg_sub]
    rfl
  rw [sum_congr rfl e, sum_add_distrib, sum_neg_distrib, sum_Ico_sub f (by omega : 1 ≤ p),
    ← sum_mul, sum_range_inv hp]
  simp only [f, map_sub, ZMod.pow_card, pow_one, Nat.sub_self]
  ring

theorem endpoint (hp : 2 < p) (h : PlaneLaws B) :
    B (0,1) (first p) (mon p 0 - mon p (p-1)) = 0 := by
  have he := h.weight (first p) (mon p 0 - mon p (p-1))
  have ht := he.snd
  rw [show p-2+1 = p-1 by omega] at ht
  have hq := ht.projective
  have hw := h.weighted_sum hp
  simp only [contribution, mul_sum] at hw
  rw [sum_comm] at hw
  simp only [telescoping hp h] at hw
  simpa only [lineSum, hw, zero_add, one_mul] using hq

end PlaneLaws
end PrimeObstruction

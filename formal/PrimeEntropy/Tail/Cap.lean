import PrimeEntropy.Tail.Marginal

/-!
# The sharp entropy bound under a coordinate cap

Scaling the cap to one, the smallest entropy sum is obtained using as
many ones as possible and putting the fractional part in one cell.
The bound includes a zero tail and does not require a positive lower
bound on the mass of the last cell.
-/

noncomputable section
open Real Finset

namespace PrimeEntropy.Tail

private def cells (x y : ℝ) (b : Bool) := if b then x else y

private theorem cells_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ b, 0 ≤ cells x y b := by
  intro b
  cases b <;> simp [cells, hx, hy]

private theorem cells_value (x y : ℝ) :
    Φ (cells x y) = negMulLog x + negMulLog y - negMulLog (x + y) := by
  simp [Φ, cells]

private theorem fract_pair {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y < 1) :
    negMulLog (Int.fract (x + y)) ≤ negMulLog x + negMulLog y := by
  rcases lt_or_ge (x+y) 1 with h | h
  · have hs := Φ_nonneg (cells_nonneg hx hy)
    rw [cells_value] at hs
    rw [Int.fract_eq_self.mpr ⟨add_nonneg hx hy,h⟩]
    exact sub_nonneg.mp hs
  let z := x+y-1
  have hz : 0 ≤ z := sub_nonneg.mpr h
  have ht : z < 1 := by unfold z; linarith
  have hf : Int.fract (x+y) = z := by
    rw [show x+y = z + ((1 : ℤ) : ℝ) by unfold z; push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hz,ht⟩]
  have hs := Φ_mono (cells_nonneg hz (sub_nonneg.mpr hx')) (A := cells x (1-x))
    (by intro b; cases b <;> simp [cells, z]; linarith)
  rw [cells_value, cells_value, show z+(1-x)=y by unfold z; ring,
    show x+(1-x)=1 by ring, negMulLog_one] at hs
  rw [hf]
  linarith only [hs]

/-- The last fractional cell bounds the entropy sum from below. -/
theorem fract_le_sum {α : Type*} (s : Finset α) {p : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    negMulLog (Int.fract (∑ i ∈ s, p i)) ≤ ∑ i ∈ s, negMulLog (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    let y := ∑ j ∈ s, p j
    have hf : Int.fract (p i + y) = Int.fract (p i + Int.fract y) := by
      conv_rhs => arg 1; arg 2; rw [Int.fract]
      rw [← add_sub_assoc, Int.fract_sub_intCast]
    rw [hf]
    exact (fract_pair (hp i) (hp' i) (Int.fract_nonneg y) (Int.fract_lt_one y)).trans
      (add_le_add_right ih _)

/-- A sharp homogeneous lower bound. -/
theorem sharp_cap {α : Type*} [Fintype α] {A : α → ℝ} {M : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hM : 0 < M) (hcap : ∀ i, A i ≤ M) :
    M * (negMulLog (Int.fract ((∑ i, A i) / M)) -
      negMulLog ((∑ i, A i) / M)) ≤ Φ A := by
  let p := fun i => A i / M
  have he : (fun i => M * p i) = A := by
    funext i
    exact mul_div_cancel₀ _ hM.ne'
  have hf := fract_le_sum univ (p := p) (fun i => div_nonneg (hA i) hM.le)
    (fun i => (div_le_one hM).mpr (hcap i))
  have hs : (∑ i, p i) = (∑ i, A i) / M := by simp only [p, sum_div]
  rw [← hs]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub hf (le_refl (negMulLog (∑ i, p i)))) hM.le
  exact h.trans_eq ((Φ_scale M p).symm.trans (congrArg Φ he))

end PrimeEntropy.Tail

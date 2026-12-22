import CutOverlaps.StepPayment
import CutOverlaps.PairIncrements

/-! Converting the number of detected levels into an absolute
gain in entropy. The factor D*l is paid for overlap of continuations. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step
open Line TestGeometry GroupGain Phase Continuations

theorem allowance (D B : ℕ) {η : ℝ} (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 0 < L →
      D * (((B*(L+1):ℕ):ℝ) * ε) ≤ η * L := by
  let r := 2*(D:ℝ)*B + 1
  have nr : 0 < r := by unfold r; positivity
  refine ⟨η/r,div_pos pos nr,?_⟩
  intro L hl
  have unit : (1:ℝ) ≤ L := by exact_mod_cast hl
  have bd : (D:ℝ) * ((B*(L+1):ℕ):ℝ) ≤ r * L := by
    unfold r
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left unit
      (by positivity : 0 ≤ (D:ℝ)*B), Nat.cast_nonneg (α := ℝ) L]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right bd (div_pos pos nr).le).trans_eq ?_
  field_simp

def income (κ γ η : ℝ) (D l : ℕ) := reward κ γ * η / (D*(l:ℝ)+1)

theorem income_pos {κ γ η : ℝ} (pk : 0 < κ) (pg : 0 < γ) (pe : 0 < η) (D l : ℕ) :
    0 < income κ γ η D l :=
  div_pos (mul_pos (reward_pos pk pg) pe) (by positivity)

theorem apply_income {a b κ γ η amount : ℝ} {D l L : ℕ}
    (pk : 0 < κ) (pg : 0 < γ) (pe : 0 < η) (hl : 0 < L)
    (paid : reward κ γ * amount ≤ D*(l:ℝ)*(b-a)) (large : η*L ≤ amount) :
    a + income κ γ η D l * L ≤ b := by
  have pr := reward_pos pk pg
  have total := (mul_le_mul_of_nonneg_left large pr.le).trans paid
  have delta := pos_of_mul_pos_right
    ((mul_pos pr (mul_pos pe (Nat.cast_pos.mpr hl))).trans_le total) (by positivity)
  rw [add_comm,← le_sub_iff_add_le,income,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0:ℝ) < D*(l:ℝ)+1)]
  linarith only [total,delta]

variable {A Y 𝕜 : Type*} [RCLike 𝕜] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜} {q : Scalar f Z} {p : Process A}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → ℤ}
    {a h η κ ε : ℝ} {z : 𝕜} {b l D L m : ℕ} {U : Finset ℕ}

theorem credit (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z) (hp : p.Positive)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Margins a h η D)
    {v₀ v₁ : Word A l} (pair : PairBound q a h M.ξ v₀ v₁) (hκ : 0 < κ)
    (W : Word A b) (room : m+l ≤ b)
    (slow : ∀ w : Path A, Drop (scale f Z w) D)
    (us : U ⊆ Finset.range (L+1))
    (detect : ∀ u ∈ U, M.K ≤ L-u ∧ η ≤ contrast μ x (2^(L-u)))
    (finish : ∀ w : Path A, ∀ u ∈ U, scale f Z w m ≤ M.β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good l κ v)) ≤ ε)
    (many : 2*η*L ≤ U.card) (err : D*(m*ε) ≤ η*L) (hl : 0 < L) :
    Dictionary.price μ x + income κ M.gain η D l * L ≤
      Dictionary.price (μ.prod (Angles.marginal p b))
        (fun t => x t.1 + shiftValue q L W z t.2) := by
  have cost (j : ℕ) (hj : j < m) :=
    payment inv hz hp pa ph pos M pair hκ W room slow us detect j hj
  have total := GroupGain.Prefix.total p μ x (shiftValue q L W z)
    (weight := weight p l κ f Z M.β U) room
    (fun j _ => weight_seen j) (fun j _ => weight_bounds slow M.start.le j) cost
  refine apply_income hκ (M.gain_pos pos) pos hl total ?_
  have initial (w : Path A) (u : ℕ) (_ : u ∈ U) :=
    not_yet ⟨z,hz⟩ f w M.start.le M.early u
  exact le_trans (by linarith only [many,err] : η*L ≤ U.card - D*(m*ε))
    (frequency slow M.start.le initial finish tail)

end CutOverlaps.Step

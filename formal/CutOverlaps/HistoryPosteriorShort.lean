import CutOverlaps.HistoryPosteriorMask
import CutOverlaps.HistoryPosteriorHamming
import DistinctPressure.PressureWeights

/-! Short guards. The error counts only the coordinates not determined
by the coarse data. The coefficient depends on the ratio n/L. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

open DistinctPressure
open DistinctPressure.Pressure (bits_le bits_le_iff bits_one bits_mul bits_pow bits_two_rpow)

variable {n : ℕ} {a L M : ℝ}

theorem discount (pos : 0 < M) (n : ℕ) (a : ℝ) :
    M^n * tolerance ((a+Pressure.bits M)*n) = tolerance (a*n) := by
  have same (x : ℝ) : Pressure.bits (tolerance x) = -x := bits_two_rpow _
  apply le_antisymm
  · apply (bits_le_iff (mul_pos (pow_pos pos _) (tolerance_pos _)) (tolerance_pos _)).mp
    rw [bits_mul (pow_pos pos _) (tolerance_pos _),bits_pow,same,same]
    exact le_of_eq (by ring)
  · apply (bits_le_iff (tolerance_pos _) (mul_pos (pow_pos pos _) (tolerance_pos _))).mp
    rw [bits_mul (pow_pos pos _) (tolerance_pos _),bits_pow,same,same]
    exact le_of_eq (by ring)

def factor (M : ℝ) (n : ℕ) (a L : ℝ) := 1+(a+Pressure.bits M)*n/L
def slack (a : ℝ) (n : ℕ) := Pressure.bits (1+tolerance (a*n))

variable [Fintype I] [Fintype A] [Nonempty A] [Fintype C]

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp hq one unit

theorem short {v : X → I → A} (s : Finset I)
    (known : ∀ x y, c y = c x → ∀ i ∉ s, v x i = v y i)
    (bound : ∀ x y, c y = c x →
      collision q z x y ≤ tolerance (L*hamming (v x) (v y)))
    (pos : 0 < L) (wide : 1 ≤ M)
    (card : (Fintype.card A:ℝ) ≤ M^n) (nn : 0 ≤ a) :
    conditional p c v ≤ factor M n a L * reported p q c z + s.card * slack a n := by
  let b := (a+Pressure.bits M)*n
  let K := mask (A := A) s (tolerance b)
  have live := zero_lt_one.trans_le wide
  have beta : 0 ≤ b := mul_nonneg (add_nonneg nn
    (bits_one.symm.le.trans (bits_le zero_lt_one wide))) (Nat.cast_nonneg _)
  have pay (x y : X) (same : c y = c x) :
      tolerance (b * hamming (v x) (v y)) ≤ K (v x) (v y) := by
    unfold K
    rw [tolerance_multiple,mask_eq _ (known x y same)]
  have columns' (w : I → A) : ∑ u, K u w ≤ (1+tolerance (a*n))^s.card := by
    unfold K
    rw [columns]
    apply pow_le_pow_left₀ (mismatch_factor_pos (tolerance_pos _).le).le
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans card)
      (tolerance_pos _).le).trans_eq (discount live n a)
  have h := encode hp hq one unit c z v (fun x y => b*hamming (v x) (v y))
    (K := K) (fun _ _ => prod_nonneg fun i _ =>
      mismatch_nonneg (ite_nonneg (tolerance_pos b).le le_rfl) _ _)
    pay columns' (pow_pos (add_pos zero_lt_one (tolerance_pos _)) _)
  rw [mean_mul,mean_distance,log_pow,mul_div_assoc] at h
  have estimate := hamming_bound hp hq one unit (c := c) (z := z) (v := v) bound
  have loss := mul_le_mul_of_nonneg_left
    ((le_div_iff₀' pos).mpr (estimate.1.trans estimate.2)) beta
  unfold factor slack
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact h.trans (add_le_add_left (add_le_add_right (by
    rw [←mul_div_assoc] at loss
    exact loss) _) _)

end CutOverlaps.History.Posterior

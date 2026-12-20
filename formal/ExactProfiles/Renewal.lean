import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace ExactProfiles.Renewal

/-- The discrete convolution, including both endpoints. -/
def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), f j * g (n-j)

/-- Prefix sums including coefficient `n`. -/
def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), f j

private theorem prefix_succ (v : ℕ → ℝ) (i : ℕ) :
    partialSum v (i+1) = partialSum v i + v (i+1) := sum_range_succ ..

/-- Finite summation by parts: evaluate the same convolution after taking
the first difference on its right argument and on its left argument. -/
private theorem conv_succ_eq (a v : ℕ → ℝ) (n : ℕ) :
    conv a v (n+1) = a 0 * partialSum v (n+1) +
      ∑ j ∈ range (n+1), (a (j+1) - a j) * partialSum v (n-j) := by
  let S := partialSum v
  let T := ∑ j ∈ range (n+1), a j * S (n-j)
  let U := ∑ j ∈ range ((n+1)+1), a j * S ((n+1)-j)
  have right : U = T + conv a v (n+1) := by
    dsimp only [U, T, conv]
    rw [sum_range_succ, sum_range_succ (f := fun j => a j * v (n+1-j))]
    have hs : ∑ j ∈ range (n+1), a j * S (n+1-j) =
        ∑ j ∈ range (n+1), (a j * S (n-j) + a j * v (n+1-j)) := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [show n+1-j = (n-j)+1 by omega]
      change a j * partialSum v ((n-j)+1) = _
      rw [prefix_succ, mul_add]
    rw [hs, sum_add_distrib]
    simp [S, partialSum, add_assoc]
  have left : U = a 0 * S (n+1) +
      ∑ j ∈ range (n+1), a (j+1) * S (n-j) := by
    dsimp only [U]
    rw [sum_range_succ']
    simp [add_comm]
  have hsub : ∑ j ∈ range (n+1), (a (j+1)-a j) * S (n-j) =
      (∑ j ∈ range (n+1), a (j+1) * S (n-j)) - T := by
    simp only [sub_mul, sum_sub_distrib, T]
  change conv a v (n+1) = a 0 * S (n+1) + _
  rw [show (∑ j ∈ range (n+1), (a (j+1)-a j) * partialSum v (n-j)) =
      (∑ j ∈ range (n+1), a (j+1) * S (n-j)) - T from hsub]
  linarith

/-- A convolution inverse of the tail coefficients has the renewal
sequence as its inclusive partialSum sums. No convergence is needed. -/
theorem renewal_eq_partialSum (b u a v : ℕ → ℝ)
    (hb : b 0 = 0) (hu : u 0 = 1)
    (hrec : ∀ n, u (n+1) = ∑ j ∈ range (n+1), b (j+1) * u (n-j))
    (ha : ∀ n, a n = 1 - ∑ j ∈ range (n+1), b j)
    (hinv : ∀ n, conv a v n = if n = 0 then 1 else 0) (n : ℕ) :
    u n = ∑ j ∈ range (n+1), v j := by
  have ha0 : a 0 = 1 := by simpa [hb] using ha 0
  have hd (i : ℕ) : a (i+1) - a i = -b (i+1) := by
    rw [ha (i+1), ha i, sum_range_succ]; ring
  have hv0 : v 0 = 1 := by simpa [conv, ha0] using hinv 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [hu, hv0]
    | succ k =>
      have hk := hinv (k+1)
      rw [conv_succ_eq] at hk
      simp only [ha0, one_mul, hd, neg_mul, sum_neg_distrib,
        Nat.succ_ne_zero, if_false] at hk
      rw [hrec]
      calc
        _ = ∑ j ∈ range (k+1), b (j+1) * partialSum v (k-j) := by
          apply sum_congr rfl
          intro j _
          rw [ih (k-j) (by omega)]
          rfl
        _ = partialSum v (k+1) := by linarith

/-- A positive nondecreasing weight bounds the unsigned error by the
weighted absolute mass divided by the first omitted weight. -/
theorem partialSum_weighted_error (v W : ℕ → ℝ) (D : ℝ)
    (hv : Summable v) (hw : Summable fun j => |v j| * W j)
    (hD : (∑' j, |v j| * W j) ≤ D)
    (hm : Monotone W) (hp : ∀ j, 0 < W j) (n : ℕ) :
    |(∑ j ∈ range (n+1), v j) - ∑' j, v j| ≤ D / W (n+1) := by
  let N := n+1
  have hv' : Summable (fun j : ℕ => v (j+N)) := (summable_nat_add_iff N).2 hv
  have habs : Summable (fun j : ℕ => |v (j+N)|) := by
    exact hv'.abs
  have hw' : Summable (fun j : ℕ => |v (j+N)| * W (j+N)) :=
    (summable_nat_add_iff (f := fun j => |v j| * W j) N).2 hw
  have tri : |∑' j : ℕ, v (j+N)| ≤ ∑' j : ℕ, |v (j+N)| := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (f := fun j : ℕ => v (j+N)) (by simpa only [Real.norm_eq_abs] using habs))
  have nonneg : 0 ≤ ∑ j ∈ range N, |v j| * W j :=
    sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hp j).le
  have split := hw.sum_add_tsum_nat_add N
  have tail : (∑' j : ℕ, |v (j+N)| * W (j+N)) ≤ D := by linarith
  have diff : (∑ j ∈ range N, v j) - ∑' j, v j = -(∑' j : ℕ, v (j+N)) := by
    linarith [hv.sum_add_tsum_nat_add N]
  change |(∑ j ∈ range N, v j) - ∑' j, v j| ≤ D / W N
  rw [diff, abs_neg, le_div_iff₀ (hp N)]
  calc
    _ ≤ (∑' j : ℕ, |v (j+N)|) * W N := mul_le_mul_of_nonneg_right tri (hp N).le
    _ = ∑' j : ℕ, |v (j+N)| * W N := tsum_mul_right.symm
    _ ≤ ∑' j : ℕ, |v (j+N)| * W (j+N) :=
      (habs.mul_right (W N)).tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_left (hm (by omega)) (abs_nonneg _)) hw'
    _ ≤ D := tail

theorem renewal_weighted_error (b u a v W : ℕ → ℝ) (D : ℝ)
    (hb : b 0 = 0) (hu : u 0 = 1)
    (hrec : ∀ n, u (n+1) = ∑ j ∈ range (n+1), b (j+1) * u (n-j))
    (ha : ∀ n, a n = 1 - ∑ j ∈ range (n+1), b j)
    (hinv : ∀ n, conv a v n = if n = 0 then 1 else 0)
    (hv : Summable v) (hw : Summable fun j => |v j| * W j)
    (hD : (∑' j, |v j| * W j) ≤ D)
    (hm : Monotone W) (hp : ∀ j, 0 < W j) (n : ℕ) :
    |u n - ∑' j, v j| ≤ D / W (n+1) := by
  rw [renewal_eq_partialSum b u a v hb hu hrec ha hinv n]
  exact partialSum_weighted_error v W D hv hw hD hm hp n

end ExactProfiles.Renewal

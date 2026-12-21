import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the prefix trials

The entries H and U below are already integrated over the parameter interval J.
A common finite-sum argument handles both the overlapping first-contact windows
and the geometric loss from the last high prefix.
-/

namespace FiniteContacts

open Filter Topology

/-- Transfer a summable nonnegative sequence through finite rows of a
nonnegative matrix whose column sums are uniformly bounded. -/
theorem summable_rows {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (row : ℕ → Finset ℕ) (k : ℕ → ℕ → ℝ) (hk : ∀ i t, 0 ≤ k i t)
    {A : ℝ} (hA : 0 ≤ A)
    (col : ∀ (s : Finset ℕ) (t : ℕ), (∑ i ∈ s, if t ∈ row i then k i t else 0) ≤ A) :
    Summable (fun i => ∑ t ∈ row i, k i t * p t) := by
  refine summable_of_sum_le (c := A * ∑' t, p t)
    (fun i => Finset.sum_nonneg fun t _ => mul_nonneg (hk i t) (hp t)) ?_
  intro s
  calc
    ∑ i ∈ s, ∑ t ∈ row i, k i t * p t =
        ∑ i ∈ s, ∑ t ∈ s.biUnion row, (if t ∈ row i then k i t else 0) * p t := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hsub := Finset.subset_biUnion_of_mem row hi
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    _ = ∑ t ∈ s.biUnion row, (∑ i ∈ s, if t ∈ row i then k i t else 0) * p t := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ t ∈ s.biUnion row, A * p t :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (col s t) (hp t)
    _ ≤ A * ∑' t, p t := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun t _ => hp t) hA

/-- Late times can be selected by the sets usable and good. The scale is
d_i / i^(1/3), E is the inverse parameter width, and low is the integrated
all-low term, typically the length of J times rho^(depth n). -/
structure Charges where
  usable : Set ℕ
  good : Set ℕ
  window : ℕ → Finset ℕ
  depth : ℕ → ℕ
  scale : ℕ → ℝ
  E : ℕ → ℝ
  rho : ℝ
  H : ℕ → ℝ
  U : ℕ → ℝ
  low : ℕ → ℝ
  err : ℕ → ℝ

namespace Charges

noncomputable section

variable (P : Charges)

def q (n : ℕ) : ℝ := P.scale n ^ 2

def back (n : ℕ) : Finset ℕ := Finset.Icc (n - P.depth n) n

def highCost : ℕ → ℝ := P.usable.indicator fun i => P.q i * P.H i

def uniqueCost : ℕ → ℝ := P.good.indicator fun n => P.q n * P.U n

def lowCost : ℕ → ℝ := P.good.indicator fun n => P.q n * P.low n

def weight : ℕ → ℝ := P.good.indicator fun n => P.q n / P.E n

/-- Deterministic size and summability assumptions. The overlap bound concerns
one fixed terminal generation t at a time. Unused windows can be empty. -/
structure Growth : Prop where
  scale_nonneg : ∀ n, 0 ≤ P.scale n
  E_pos : ∀ n, 0 < P.E n
  H_nonneg : ∀ i ∈ P.usable, 0 ≤ P.H i
  U_nonneg : ∀ n ∈ P.good, 0 ≤ P.U n
  low_nonneg : ∀ n ∈ P.good, 0 ≤ P.low n
  rho_nonneg : 0 ≤ P.rho
  rho_lt : P.rho < 1
  overlap : ∃ A ≥ (0 : ℝ), ∀ (s : Finset ℕ) (t : ℕ),
    (∑ i ∈ s, if t ∈ P.window i then P.scale i / P.E i else 0) ≤ A
  neighbors : ∀ n ∈ P.good, ∀ i ∈ P.back n, i ∈ P.usable
  compare : ∃ L ≥ (0 : ℝ), ∀ n ∈ P.good, ∀ i ∈ P.back n, P.q n ≤ L * P.q i
  low_sum : Summable P.lowCost
  divergent : ¬ Summable P.weight
  err_tends : Tendsto P.err atTop (𝓝 0)

/-- Pay for a high prefix by a contact in its window. -/
def Pay (mass : ℕ → ℝ) : Prop :=
  ∃ a > (0 : ℝ), ∀ i ∈ P.usable, a * P.scale i * P.H i ≤ mass i / P.E i

/-- The step immediately after the last high vertex carries no decay. -/
def Split : Prop :=
  ∀ n ∈ P.good, P.U n ≤ P.low n +
    ∑ i ∈ P.back n, P.rho ^ (n - i - 1) * P.H i

/-- The bad-event probability is compared at each sufficiently late good n. -/
def Reduction (bad : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, n ∈ P.good → bad ≤ P.err n + C * P.E n * P.U n

variable {P} {mass p : ℕ → ℝ} {bad : ℝ}

theorem q_nonneg (P : Charges) (n : ℕ) : 0 ≤ P.q n := sq_nonneg _

theorem Growth.high_nonneg (g : P.Growth) (i : ℕ) : 0 ≤ P.highCost i :=
  Set.indicator_nonneg (fun j hj => mul_nonneg (P.q_nonneg j) (g.H_nonneg j hj)) i

theorem Growth.unique_nonneg (g : P.Growth) (n : ℕ) : 0 ≤ P.uniqueCost n :=
  Set.indicator_nonneg (fun j hj => mul_nonneg (P.q_nonneg j) (g.U_nonneg j hj)) n

/-- The summability labelled sumH in Section 6.1. The same sequence p pays
for every window, even when the windows overlap. -/
theorem sumH (g : P.Growth) (pay : P.Pay mass)
    (hp : ∀ t, 0 ≤ p t) (hs : Summable p)
    (hw : ∀ i, mass i ≤ ∑ t ∈ P.window i, p t) : Summable P.highCost := by
  obtain ⟨a, ha, hpay⟩ := pay
  obtain ⟨A, hA, overlap⟩ := g.overlap
  have hn : ∀ i, 0 ≤ P.scale i / P.E i :=
    fun i => div_nonneg (g.scale_nonneg i) (g.E_pos i).le
  have hrow := summable_rows hp hs P.window (fun i _ => P.scale i / P.E i)
    (fun i _ => hn i) hA overlap
  apply (summable_mul_left_iff ha.ne').mp
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg ha.le (g.high_nonneg i)) ?_ hrow
  intro i
  by_cases hi : i ∈ P.usable
  · rw [highCost, Set.indicator_of_mem hi, ← Finset.mul_sum]
    calc
      a * (P.q i * P.H i) = P.scale i * (a * P.scale i * P.H i) := by
        unfold q
        ring
      _ ≤ P.scale i * (mass i / P.E i) :=
        mul_le_mul_of_nonneg_left (hpay i hi) (g.scale_nonneg i)
      _ = P.scale i / P.E i * mass i := by rw [← mul_div_assoc, mul_div_right_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw i) (hn i)
  · rw [highCost, Set.indicator_of_notMem hi, mul_zero]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hn i) (hp t)

/-- Sum the geometric factors down a column by injecting n into n - i.
In particular both n = i and n = i + 1 contribute weight one. -/
theorem geometric_rows (g : P.Growth) (hs : Summable P.highCost) :
    Summable (fun n => ∑ i ∈ P.back n, P.rho ^ (n - i - 1) * P.highCost i) := by
  let f : ℕ → ℝ := fun k => P.rho ^ (k - 1)
  have hf : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa only [f, Nat.add_sub_cancel] using summable_geometric_of_lt_one g.rho_nonneg g.rho_lt
  have hpos : ∀ k, 0 ≤ f k := fun _ => pow_nonneg g.rho_nonneg _
  refine summable_rows (A := ∑' k, f k) g.high_nonneg hs P.back (fun n i => f (n - i))
    (fun _ _ => hpos _) (tsum_nonneg hpos) ?_
  intro s i
  let t := s.filter fun n => i ∈ P.back n
  have hge : ∀ n ∈ t, i ≤ n := fun _ hn =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).2).2
  have hinj : Set.InjOn (fun n => n - i) (↑t : Set ℕ) := by
    intro m hm n hn heq
    calc
      m = m - i + i := (Nat.sub_add_cancel (hge m hm)).symm
      _ = n - i + i := congrArg (fun k => k + i) heq
      _ = n := Nat.sub_add_cancel (hge n hn)
  rw [← Finset.sum_filter (fun n => i ∈ P.back n) (fun n => f (n - i))]
  rw [← Finset.sum_image (f := f) hinj]
  exact hf.sum_le_tsum _ fun k _ => hpos k

/-- The summability labelled sumU in Section 6.1. -/
theorem sumU (g : P.Growth) (split : P.Split) (hs : Summable P.highCost) :
    Summable P.uniqueCost := by
  obtain ⟨L, hL, compare⟩ := g.compare
  have rhs := g.low_sum.add ((geometric_rows g hs).mul_left L)
  refine Summable.of_nonneg_of_le g.unique_nonneg ?_ rhs
  intro n
  by_cases hn : n ∈ P.good
  · rw [uniqueCost, lowCost, Set.indicator_of_mem hn, Set.indicator_of_mem hn]
    apply (mul_le_mul_of_nonneg_left (split n hn) (P.q_nonneg n)).trans
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    apply add_le_add_right
    refine Finset.sum_le_sum fun i hi => ?_
    have hu := g.neighbors n hn i hi
    rw [highCost, Set.indicator_of_mem hu]
    have hp := mul_nonneg (pow_nonneg g.rho_nonneg (n - i - 1)) (g.H_nonneg i hu)
    exact (mul_le_mul_of_nonneg_right (compare n hn i hi) hp).trans_eq (by ring)
  · rw [uniqueCost, lowCost, Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, zero_add]
    exact mul_nonneg hL (Finset.sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg g.rho_nonneg _) (g.high_nonneg i))

/-- A positive bad mass would make the divergent weight summable, by
absorbing half the mass in the error and multiplying by q / E. -/
theorem zero_of_reduction (g : P.Growth) (hs : Summable P.uniqueCost)
    (hb : 0 ≤ bad) (red : P.Reduction bad) : bad = 0 := by
  obtain ⟨C, hC, hr⟩ := red
  by_contra hne
  have hhalf : 0 < bad / 2 := half_pos (lt_of_le_of_ne hb (Ne.symm hne))
  apply g.divergent
  apply (summable_mul_left_iff hhalf.ne').mp
  apply (hs.mul_left C).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hr, (tendsto_order.mp g.err_tends).2 _ hhalf] with n hn he
  by_cases h : n ∈ P.good
  · rw [weight, uniqueCost, Set.indicator_of_mem h, Set.indicator_of_mem h]
    have hq := div_nonneg (P.q_nonneg n) (g.E_pos n).le
    rw [Real.norm_of_nonneg (mul_nonneg hhalf.le hq)]
    have hmain : bad / 2 ≤ C * P.E n * P.U n := by linarith [hn h]
    calc
      bad / 2 * (P.q n / P.E n) ≤ C * P.E n * P.U n * (P.q n / P.E n) :=
        mul_le_mul_of_nonneg_right hmain hq
      _ = C * (P.E n * (P.q n / P.E n) * P.U n) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ (g.E_pos n).ne']
  · rw [weight, uniqueCost, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
      mul_zero, mul_zero, norm_zero]

theorem bad_eq_zero (g : P.Growth) (pay : P.Pay mass) (split : P.Split)
    (red : P.Reduction bad) (hb : 0 ≤ bad)
    (hp : ∀ t, 0 ≤ p t) (hs : Summable p)
    (hw : ∀ i, mass i ≤ ∑ t ∈ P.window i, p t) : bad = 0 :=
  zero_of_reduction g (sumU g split (sumH g pay hp hs hw)) hb red

end
end Charges
end FiniteContacts

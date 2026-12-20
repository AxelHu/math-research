import SliceOscillations.Visits.CommonGap

/-! A bounded gap after a finite transient gives a positive lower
bound in every long averaging interval, including intervals starting
inside the transient. The threshold may depend on its length. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.Counting

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Maximal

def pieces (f : ℕ → ℝ) (s n : ℕ) := ∑ i ∈ Finset.range n, f (i+s)

theorem split (f : ℕ → ℝ) (s m n : ℕ) :
    pieces f s (m+n) = pieces f s m + pieces f (s+m) n := by
  unfold pieces
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg f (by omega)

theorem nonnegative {f : ℕ → ℝ} (p : ∀ i, 0 ≤ f i) (s n : ℕ) : 0 ≤ pieces f s n :=
  Finset.sum_nonneg fun _ _ => p _

def Gaps (f : ℕ → ℝ) (N L : ℕ) : Prop :=
  ∀ s ≥ N, ∃ k < L, f (s+k) = 1

theorem one {f : ℕ → ℝ} {N L : ℕ} (p : ∀ i, 0 ≤ f i)
    (h : Gaps f N L) {s : ℕ} (b : N ≤ s) : 1 ≤ pieces f s L := by
  obtain ⟨k,t,g⟩ := h s b
  rw [← g,Nat.add_comm]
  exact Finset.single_le_sum (f := fun i => f (i+s)) (fun _ _ => p _) (Finset.mem_range.mpr t)

theorem many {f : ℕ → ℝ} {N L : ℕ} (p : ∀ i, 0 ≤ f i)
    (h : Gaps f N L) (s m : ℕ) : (m:ℝ) ≤ pieces f s (N+L*m) := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact nonnegative p _ _
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,split,Nat.cast_succ]
    exact add_le_add ih (one p h (by omega))

theorem floor_bound {f : ℕ → ℝ} {N L : ℕ} (p : ∀ i, 0 ≤ f i)
    (h : Gaps f N L) (l : 0 < L) (s : ℕ) {n : ℕ} (b : 2*(N+L) ≤ n) :
    1/(2*(L:ℝ)) < avg (fun i => f (i+s)) n := by
  let m := (n-N)/L
  have id : (n-N)%L + L*m = n-N := Nat.mod_add_div _ _
  have rem := Nat.mod_lt (n-N) l
  have low : n < 2*(L*m) := by omega
  have z : (n:ℝ) < 2*(L:ℝ)*m := by rw [mul_assoc]; exact_mod_cast low
  have cmp : (m:ℝ) ≤ pieces f s n := by
    have eq : n = N + L*m + (n-N)%L := by omega
    conv_rhs => rw [eq,split]
    exact (many p h s m).trans (le_add_of_nonneg_right (nonnegative p _ _))
  have q : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ (n:ℝ)⁻¹))
  rw [inv_mul_eq_div,div_lt_div_iff₀ (by positivity) q,one_mul,mul_comm (m:ℝ)]
  exact z

end SliceOscillations.Visits.Counting

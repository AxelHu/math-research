import CutOverlaps.PacketIncome

/-! Group old coordinates in any deterministic way. The active
fraction is measured from individual conditional variances, and its
mean is the average probability of activation across groups. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K : Type*} [Fintype K] {m r : ℕ}
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (group : Fin m → Fin r) (n : ℕ) (η : ℝ)

def subTrace (j : Fin r) (x : Samples p) :=
  ∑ i ∈ univ.filter (fun i => group i = j), variance (p i) (f i) (x i) (Y i) n

def hot (j : Fin r) := {x | η ≤ subTrace p f Y group n j x}

def fraction (x : Samples p) :=
  (∑ j, (hot p f Y group n η j).indicator (fun _ => (1:ℝ)) x) / r

def incidence :=
  (∑ j, (Narrow.copies p).real (hot p f Y group n η j)) / r

theorem subTrace_nn (j : Fin r) (x : Samples p) : 0 ≤ subTrace p f Y group n j x := by
  refine sum_nonneg fun i _ => ?_
  rw [variance,Cell.weights]
  exact sum_nonneg fun a _ => mul_nonneg (Cell.nonnegative _ _ _ a) (sq_nonneg _)

theorem subTrace_total (x : Samples p) :
    ∑ j, subTrace p f Y group n j x = totalVariance p f Y n x := by
  have maps (i : Fin m) (_ : i ∈ univ) : group i ∈ univ := mem_univ _
  exact sum_fiberwise_of_maps_to maps _

theorem fraction_le (hr : 0 < r) (x : Samples p) : fraction p f Y group n η x ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < r)).mpr
  have h (j : Fin r) : (hot p f Y group n η j).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
    rw [Set.indicator]
    split <;> norm_num
  simpa using sum_le_sum (s := univ) fun j _ => h j

theorem fraction_trace (hr : 0 < r) (x : Samples p) :
    (r:ℝ)*fraction p f Y group n η x * η ≤ totalVariance p f Y n x := by
  rw [fraction,mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0),sum_mul,←subTrace_total p f Y group]
  refine sum_le_sum fun j _ => ?_
  by_cases h : x ∈ hot p f Y group n η j
  · rw [Set.indicator_of_mem h,one_mul]
    exact h
  rw [Set.indicator_of_notMem h,zero_mul]
  exact subTrace_nn p f Y group n j x

theorem mean_fraction :
    (∫ x, fraction p f Y group n η x ∂Narrow.copies p) =
      incidence p f Y group n η := by
  simp only [fraction,incidence,integral_div]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact congrArg (· / (r:ℝ)) (sum_congr rfl fun _ _ =>
    integral_indicator_one (Set.to_countable _).measurableSet)

end CutOverlaps.Dictionary.Packet

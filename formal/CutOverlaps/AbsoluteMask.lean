import CutOverlaps.AbsoluteTransfer

noncomputable section

/-! Use a common expensive set across the physical
shifts, after proving the predictable bound separately
for each shift. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E)

def expensive (η : ℝ) (n : ℕ) (x : Samples p) :=
  (range n).filter fun k => ∃ θ, η ≤ ∑ i, w.rate p θ k i x

def all (i : Fin m) (x : Samples p) (k : ℕ) :=
  ∑ θ, Reference.motion (p i) (w.mark i) (w.field p x i) (Reference.grid θ)
    (Rectangle.value p i x) k

def levels (i : Fin m) (x : Samples p) :=
  Ico (w.start (w.marks p x) i) (w.stop (w.marks p x))

def cheap (η : ℝ) (n : ℕ) (i : Fin m) (x : Samples p) :=
  Transfer.cheap (w.expensive p η n x) (w.levels p i x) (w.all p i x)

def total (i : Fin m) (x : Samples p) :=
  ∑ k ∈ w.levels p i x, w.all p i x k

theorem all_nn (i : Fin m) (x : Samples p) (k : ℕ) : 0 ≤ w.all p i x k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cheap_nn (η : ℝ) (n : ℕ) (i : Fin m) (x : Samples p) :
    0 ≤ w.cheap p η n i x := by
  unfold cheap Transfer.cheap
  refine sum_nonneg fun k _ => ?_
  split <;> [exact le_rfl;exact w.all_nn p i x k]

theorem total_nn (i : Fin m) (x : Samples p) : 0 ≤ w.total p i x :=
  sum_nonneg fun k _ => w.all_nn p i x k

theorem clock {n : ℕ} (x : Samples p) (room : w.stop (w.marks p x) ≤ n) (i : Fin m) :
    w.levels p i x = (range n).filter (fun k => w.active p k i x) := by
  ext k
  simp only [levels,mem_Ico,mem_filter,mem_range,active]
  omega

theorem exposure {n : ℕ} (x : Samples p) (room : w.stop (w.marks p x) ≤ n)
    (i : Fin m) (η : ℝ) :
    w.cheap p η n i x =
      ∑ k ∈ range n, if k ∈ w.expensive p η n x then 0 else ∑ θ, w.change p θ k i x := by
  rw [cheap,Transfer.cheap,w.clock p x room i,sum_filter]
  exact sum_congr rfl fun k _ => by
    by_cases h : w.active p k i x <;> simp [h,all,change]

end CutOverlaps.Dictionary.Frames

/-! No single-shift predictability condition is placed
on the common union of exceptional levels. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E)

theorem column {n k : ℕ} (hk : k < n) (x : Samples p) (η : ℝ) :
    ∑ i, (if k ∈ w.expensive p η n x then 0 else ∑ θ, w.change p θ k i x) ≤
      ∑ θ, Predict.paid (w.change p θ) (w.gate p θ η) k x := by
  by_cases h : k ∈ w.expensive p η n x
  · simp only [if_pos h,sum_const_zero]
    refine sum_nonneg fun θ _ => ?_
    unfold Predict.paid
    split
    · exact sum_nonneg fun i _ => (w.bounds p θ k i x).1
    exact le_rfl
  have hold (θ : K → Fin 3) : x ∈ w.gate p θ η k := by
    exact lt_of_not_ge fun bad => h (mem_filter.mpr ⟨mem_range.mpr hk,θ,bad⟩)
  simp only [if_neg h,Predict.paid,if_pos (hold _)]
  exact (sum_comm).le

theorem charges {n : ℕ} (x : Samples p) (room : w.stop (w.marks p x) ≤ n) (η : ℝ) :
    ∑ i, w.cheap p η n i x ≤
      ∑ θ, Predict.carry (w.change p θ) (w.gate p θ η) n x := by
  simp_rw [w.exposure p x room _ η,Predict.carry]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun k hk => w.column p (mem_range.mp hk) x η

theorem unrestricted (x : Samples p) (i : Fin m) :
    w.total p i x ≤ (Fintype.card (K → Fin 3):ℝ) *
      (5 * Fintype.card K * bits ((p i).weight (x i))) := by
  have h := Reference.allowance (p i) (w.mark i) (w.field p x i) (x i) (w.levels p i x)
  simp_rw [Reference.account] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Reference.priced (p i) (w.mark i) (w.field p x i) (x i))
      (by positivity)) (by positivity))

end CutOverlaps.Dictionary.Frames

/-! Expected reference-motion budgets in terms only
of the spelling entropies, dimension and clock length. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P]

def shifts (K : Type*) [Fintype K] : ℝ := Fintype.card (K → Fin 3)

theorem cheap_price (law : Predict.marginals p P)
    {n : ℕ} (room : ∀ x, w.stop (w.marks p x) ≤ n) {η : ℝ} (hn : 0 ≤ η) :
    (∫ x, ∑ i, w.cheap p η n i x ∂P) ≤ shifts K * amount p P K η n := by
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite
    (fun x => w.charges p x (room x) η)) ?_
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine (sum_le_sum fun θ _ => w.gated p θ P law hn n).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,shifts]

theorem total_price (law : Predict.marginals p P) :
    (∫ x, ∑ i, w.total p i x ∂P) ≤ shifts K * (5*Fintype.card K*separate p) := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),separate,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (integral_mono Integrable.of_finite Integrable.of_finite
    (fun x => w.unrestricted p x i)).trans_eq ?_
  rw [integral_const_mul,integral_const_mul,ungated p P law,shifts]

end CutOverlaps.Dictionary.Frames

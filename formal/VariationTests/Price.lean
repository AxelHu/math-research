import VariationTests.Fiber

/-! The sum of all conditional information prices equals the price
of the complete word. The sample space may have many realizations of
the same word, with arbitrary nonnegative weights. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {Ω D Y : Type*}

/-- The suffix at time t is equivalent to its first letter and its next suffix. -/
def Refines (n : ℕ) (y : ℕ → Ω → Y) (d : ℕ → Ω → D) : Prop :=
  ∀ i < n, ∀ x z, y i x = y i z ↔ y (i+1) x = y (i+1) z ∧ d i x = d i z

variable {n : ℕ} {y : ℕ → Ω → Y} {d : ℕ → Ω → D}

theorem Refines.later (h : Refines n y d) {x z : Ω} {i j : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) (hy : y i x = y i z) : y j x = y j z := by
  induction j, hij using Nat.le_induction with
  | base => exact hy
  | succ j _ ih => exact ((h j hjn x z).mp (ih (Nat.le_of_succ_le hjn))).1

variable [Fintype Ω] [Fintype D] [Fintype Y] [DecidableEq Y] [DecidableEq D]
  {w : Ω → ℝ} {u : D → ℝ}

def stepKL (p u : D → ℝ) : ℝ := ∑ a, p a * log (p a / u a)

def price (n : ℕ) (w : Ω → ℝ) (y : ℕ → Ω → Y) (d : ℕ → Ω → D) (u : D → ℝ) : ℝ :=
  ∑ x, w x * (log (cell w (y 0) (y 0 x)) - log (cell w (y n) (y n x))
    - ∑ i ∈ range n, log (u (d i x)))

omit [Fintype Y] [Fintype D] in
theorem Refines.actual (h : Refines n y d) (hw : ∀ x, 0 ≤ w x)
    {i : ℕ} (hi : i < n) {x : Ω} (hx : 0 < w x) :
    onFiber w (y (i+1)) (d i) u (y (i+1) x) (d i x) =
    cell w (y i) (y i x) / cell w (y (i+1)) (y (i+1) x) := by
  have hc := cell_pos (y := y (i+1)) hw hx
  rw [onFiber, if_neg hc.ne', joint]
  congr 1
  unfold cell
  rw [filter_filter]
  have he : (fun z => y (i+1) z = y (i+1) x ∧ d i z = d i x) =
      (fun z => y i z = y i x) :=
    funext fun z => propext (h i hi z x).symm
  simp_rw [he]

theorem Refines.charge (h : Refines n y d)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ a, 0 < u a) :
    ∑ x, w x * ∑ i ∈ range n, stepKL (onFiber w (y (i+1)) (d i) u (y (i+1) x)) u
      = price n w y d u := by
  let f := fun (i : ℕ) (s : Y) (a : D) =>
    log (onFiber w (y (i+1)) (d i) u s a / u a)
  calc
    _ = ∑ x, w x * ∑ i ∈ range n, f i (y (i+1) x) (d i x) := by
      simp_rw [mul_sum]
      rw [sum_comm, sum_comm (s := univ) (t := range n)]
      exact sum_congr rfl fun i _ => (disintegrate hw _ _ u (f i)).symm
    _ = price n w y d u := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hw x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      have hc (t : ℕ) := cell_pos (y := y t) hw hx
      have he (i : ℕ) (hi : i ∈ range n) :
          f i (y (i+1) x) (d i x) =
            log (cell w (y i) (y i x)) - log (cell w (y (i+1)) (y (i+1) x)) -
              log (u (d i x)) := by
        dsimp [f]
        rw [h.actual hw (mem_range.mp hi) hx,
          log_div (div_pos (hc i) (hc (i+1))).ne' (hu _).ne',
          log_div (hc i).ne' (hc (i+1)).ne']
      rw [sum_congr rfl he, sum_sub_distrib, sum_range_sub'
        (fun i => log (cell w (y i) (y i x)))]

end VariationTests

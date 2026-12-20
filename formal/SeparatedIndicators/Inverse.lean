import SeparatedIndicators.Green

/-!
Exact inverse and uniqueness for the tridiagonal Dirichlet problem.
The convolution includes column zero, which vanishes identically.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def response (t : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range n, f j*green t n j i

theorem response_zero (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    response t n f 0 = 0 := by
  simp [response,green_zero]

theorem response_end (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    response t n f n = 0 := by
  unfold response
  apply sum_eq_zero
  intro j hj
  rw [green_end t (mem_range.mp hj).le,mul_zero]

theorem row_response {t : ℝ} {n i : ℕ} (ht : 0 < t) (hl : t < 1)
    (hi : 0 < i) (hu : i < n) (f : ℕ → ℝ) :
    row t (response t n f) i = f i := by
  have h : row t (response t n f) i =
      ∑ j ∈ range n, f j*row t (green t n j) i := by
    unfold row response
    rw [mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [h,sum_eq_single_of_mem i (mem_range.mpr hu)]
  · simp [row_green ht hl hi hu]
  · intro j _ hj
    rw [row_green ht hl hi hu,if_neg hj.symm,mul_zero]

theorem inverse {t : ℝ} {n : ℕ} {f z : ℕ → ℝ}
    (ht : 0 < t) (hl : t < 1) (hz : z 0 = 0) (hn : z n = 0)
    (hr : ∀ i, 0 < i → i < n → row t z i = f i) :
    ∀ i ≤ n, z i = ∑ j ∈ range n, f j*green t n j i := by
  have h0 : z 0 = response t n f 0 := by rw [hz,response_zero]
  have he : z n = response t n f n := by rw [hn,response_end]
  have hs (i : ℕ) (hi : 0 < i) (hu : i < n) :
      row t z i = row t (response t n f) i := by
    rw [hr i hi hu,row_response ht hl hi hu]
  intro i hi
  exact le_antisymm
    (maximum ht.le hl h0.le he.le (fun j hj hu _ => (hs j hj hu).le) i hi)
    (maximum ht.le hl h0.ge he.ge (fun j hj hu _ => (hs j hj hu).ge) i hi)

theorem two_sources {t : ℝ} {n j k : ℕ} {z : ℕ → ℝ}
    (ht : 0 < t) (hl : t < 1) (hj : j < n) (hk : k < n)
    (hz : z 0 = 0) (hn : z n = 0) (a b : ℝ)
    (hr : ∀ i, 0 < i → i < n →
      row t z i = (if i = j then a else 0)+(if i = k then b else 0)) :
    ∀ i ≤ n, z i = a*green t n j i + b*green t n k i := by
  intro i hi
  rw [inverse ht hl hz hn hr i hi]
  simp [add_mul,ite_mul,sum_add_distrib,hj,hk]

end SeparatedIndicators.Obstacle

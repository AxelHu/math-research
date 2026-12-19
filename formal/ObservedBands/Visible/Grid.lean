import ObservedBands.Visible.Kernel

/-! Product grid and the weighted squared distance to its nodes.
Only the final expectation depends on the dimension. -/

noncomputable section
namespace Visible
open Finset

variable {ι : Type*} [Fintype ι] {N : ℕ}

def density (z : ι → ℂ) (k : ι → Fin N) := ∏ i, mass (z i) (k i)
def deviation (z : ι → ℂ) (k : ι → Fin N) := ∑ i, error (z i) (k i)

theorem density_nonnegative (z : ι → ℂ) (k : ι → Fin N) : 0≤density z k :=
  prod_nonneg fun _ _ => mass_nonnegative _ _

theorem deviation_nonnegative (z : ι → ℂ) (k : ι → Fin N) : 0≤deviation z k :=
  sum_nonneg fun _ _ => sq_nonneg _

variable [DecidableEq ι]

theorem density_one (hN : 0<N) {z : ι → ℂ} (hz : ∀ i, ‖z i‖=1) :
    ∑ k : ι → Fin N, density z k=1 := by
  unfold density
  rw [←Fintype.prod_sum (fun i (j : Fin N) => mass (z i) j)]
  exact prod_eq_one fun i _ => mass_one hN (hz i)

theorem marginal (hN : 0<N) {z : ι → ℂ} (hz : ∀ i, ‖z i‖=1)
    (i : ι) (f : Fin N → ℝ) :
    ∑ k : ι → Fin N, density z k*f (k i) = ∑ j : Fin N, mass (z i) j*f j := by
  let a (l : ι) (j : Fin N) := mass (z l) j*(if l=i then f j else 1)
  have ha (k : ι → Fin N) : density z k*f (k i) = ∏ l, a l (k l) := by
    unfold a density
    rw [prod_mul_distrib,prod_ite_eq' _ i]
    simp
  simp_rw [ha]
  rw [←Fintype.prod_sum a,prod_eq_single i]
  · simp [a]
  · intro j _ hji
    simp only [a,if_neg hji,mul_one]
    exact mass_one hN (hz j)
  · simp

theorem mean_deviation (hN : 0<N) {z : ι → ℂ} (hz : ∀ i, ‖z i‖=1) :
    ∑ k : ι → Fin N, density z k * deviation z k ≤
      Fintype.card ι * (4/(N:ℝ)) := by
  simp only [deviation,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : ι, 4/(N:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [marginal hN hz i (error (z i))]
      exact mean_square hN (hz i)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end Visible

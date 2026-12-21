import CutOverlaps.ShiftCover

/-! A pointwise distance budget computed once from the
original law. A different shift may be used on each node,
with no multiplicity charge upon averaging. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {E K : Type*} [PseudoMetricSpace E] [Fintype K]
    (b : Dyadic.Chart E K) (p : Law E) (n : ℕ)

def reserve (i : Fin p.size) := ∑ θ, (b.three θ).charge p i n

theorem reserve_nn (i : Fin p.size) : 0 ≤ reserve b p n i :=
  sum_nonneg fun θ _ => (b.three θ).positive p i n

theorem cover (θ : K → Fin 3) (i : Fin p.size) :
    (b.three θ).charge p i n ≤ reserve b p n i :=
  single_le_sum (fun t _ => (b.three t).positive p i n) (mem_univ θ)

theorem anchor (i j : Fin p.size) (θ : K → Fin 3)
    (eq : (b.three θ).cell n (p.value i) = (b.three θ).cell n (p.value j)) :
    (2:ℝ)^n * dist (p.value i) (p.value j) ≤ reserve b p n i + reserve b p n j := by
  have h := mul_le_mul_of_nonneg_left (Cell.anchor p _ i j eq) (by positivity : 0 ≤ (2:ℝ)^n)
  rw [mul_add] at h
  exact h.trans (add_le_add (cover b p n θ i) (cover b p n θ j))

theorem reserve_average :
    ∑ i, p.weight i * reserve b p n i = b.ordinary p n := by
  simp only [reserve,mul_sum,Dyadic.Chart.ordinary,Dyadic.dispersion,
    Dyadic.express,Int.natCast_nonneg,if_true,Int.toNat_natCast]
  rw [sum_comm]
  exact sum_congr rfl fun θ _ => ((b.three θ).mean p n).symm

end CutOverlaps.Dictionary.Narrow

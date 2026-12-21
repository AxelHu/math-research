import CutOverlaps.GridCoding
import CutOverlaps.StationaryPrice

/-! Both output grids lie in the sparse schedule. The same
translate works for every letter at every sufficiently large
size, using stationarity only for the input point. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase
open Grid

theorem low_power {N : ℕ} (hN : 6 ≤ N) : low N = 2^(N-3) := by
  have e : (2:ℕ)^N = 2^(N-3) * 8 := by
    calc
      _ = 2^(N-3+3) := by rw [Nat.sub_add_cancel (by omega : 3 ≤ N)]
      _ = _ := by rw [pow_add]; norm_num
  rw [low,e,Nat.mul_div_cancel _ (by decide : 0 < 8)]

theorem fine_power (N : ℕ) : fine N = 2^(N*6) := by rw [fine,pow_mul]

theorem low_big {N : ℕ} (hN : 6 ≤ N) : N+1 ≤ low N := by
  rw [low_power hN]
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n+1-3 = (n-3)+1 by omega,pow_succ]
    omega

theorem fine_big (N : ℕ) : N+1 ≤ fine N := by
  rw [fine_power]
  exact le_trans N.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega : N ≤ N*6))

namespace Coding

variable {A I : Type*} [MeasurableSpace A] [Fintype I] {g : Coding A I}
    {p : Process A} {θ : ℝ} {N : ℕ}

theorem Good.mass (h : g.Good p.law θ) (i : ℕ)
    {k n : ℕ} (eq : k = 2^n) (large : 2 ≤ n) (big : N+1 ≤ k) :
    p.law.real (shift i ⁻¹' edge g.value k θ (radius k)) ≤ (Fintype.card I:ℝ)/((N:ℝ)+1) := by
  rw [p.shift_measure (g.edge_measurable _ _ _)]
  subst k
  exact (h n large).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast big))

theorem Good.both (h : g.Good p.law θ) (i : ℕ) (hN : 6 ≤ N) :
    p.law.real (shift i ⁻¹' edge g.value (low N) θ (radius (low N))) +
    p.law.real (shift ((0:ℕ):ℤ) ⁻¹' edge g.value (fine N) θ (radius (fine N))) ≤
      (2*Fintype.card I:ℝ)/((N:ℝ)+1) := by
  rw [two_mul,add_div]
  exact add_le_add
    (h.mass i (low_power hN) (by omega) (low_big hN))
    (h.mass 0 (fine_power N) (by omega) (fine_big N))

end Coding
end CutOverlaps.Phase

import CutOverlaps.HistoryDiskDrop
import CutOverlaps.HistoryCylinderFast

/-! Uniform continuation through a common, possibly very long,
suffix. A fixed Taylor order suffices for the shorter target
precision, even when the length ratio is unbounded. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase Angles Components
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}


theorem Bound.two_radii (h : Bound f a R M) (short : Bound f a r ε)
    (small : r ≤ 1) (near : z ∈ ball a R) (unit : dist z a ≤ 1) (n : ℕ) :
    ‖f z‖ ≤ n * (2/r)^n*ε + (2/R*dist z a)^n*M := by
  let p := ∑ j ∈ Finset.range n, coeff a f j * (z-a)^j
  have hi : 1 ≤ 2/r := (one_le_div short.positive).mpr (small.trans (by norm_num))
  have hp : ‖p‖ ≤ n * (2/r)^n*ε := by
    unfold p
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (2/r)^n*ε := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [norm_mul,norm_pow,←dist_eq_norm]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ dist_nonneg unit)).trans ((short.coeff_le j).trans
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hi (Finset.mem_range.mp hj).le) short.nn))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]
  exact (norm_le_norm_sub_add (f z) p).trans
    ((add_le_add (h.remainder n near) hp).trans_eq (add_comm _ _))

theorem shrink_power (k B E N : ℕ) :
    k * (2/period (B*N))^k * period ((k*B+E)*N) = (k * (2:ℝ)^k) * period (E*N) := by
  rw [Nat.add_mul,Nat.mul_assoc,period_add,Jet.power k,div_pow]
  have h := (period_pos (B*N)).ne'
  field_simp

theorem transfer {w : ℕ → ℝ} (fast : Cylinder.Fast w) (rp : 0 < R)
    (mp : 0 ≤ M) (lp : 0 ≤ L) (B E : ℕ) :
    ∃ F : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N ≥ k, ∀ a z : ℂ, ∀ f : ℂ → ℂ,
      Bound f a R M → Bound f a (period (B*N)) (period (F*N)) →
      z ∈ ball a R → dist z a ≤ 1 → dist z a ≤ L * w k → ‖f z‖ ≤ period (E*k) := by
  obtain ⟨n,_,event⟩ := fast.2 (E+1)
  let C := n * (2:ℝ)^n
  let T := (2/R*L)^n*M
  refine ⟨n*B+(E+1),?_⟩
  filter_upwards [event, Jet.absorb (Nat.lt_succ_self E) (C+T)] with k h enough
  intro N high a z f big small near unit bound
  refine (big.two_radii small (Jet.unit _) near unit n).trans ?_
  rw [shrink_power]
  rw [add_mul] at enough
  refine (add_le_add ?_ ?_).trans enough
  · exact mul_le_mul_of_nonneg_left (Jet.anti (Nat.mul_le_mul_left _ high)) (by positivity)
  calc
    _ ≤ (2/R * (L*w k))^n*M := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left bound (by positivity)) n) mp
    _ = T*(w k)^n := by unfold T; rw [←mul_assoc,mul_pow]; ring
    _ ≤ T*period ((E+1)*k) := mul_le_mul_of_nonneg_left h (by unfold T; positivity)


end CutOverlaps.History.Disks

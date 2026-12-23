import CutOverlaps.PlaceSelectSpliceTests
import CutOverlaps.PlaceSelectSpliceRenew

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure Defect

/-- The dimension coefficient in a complex system can reach two. Pay
for the cost error twice before using the remaining pressure surplus. -/
theorem planar_drop {x : Defect.Reading} {Q T : Packet} {d H u c θ M g : ℝ}
    (h : Bounds x Q T n m d H u c θ θ θ)
    (hd : 0 ≤ d) (cap : d ≤ 2) (hc : 0 ≤ c) (pos : 0 < θ) (small : θ < 1/2)
    (size : H ≤ M * n) (gain : g * n ≤ H - d * u)
    (budget : 7 * θ * (2*c) + 5 * θ + 2 * θ * M ≤ g / 3)
    (err : x.error ≤ g / 36 * n) :
    T.defect d ≤ m * Q.defect d - g * n / 2 := by
  have info := h.joined pos.le small.le size
  have cost := mul_le_mul_of_nonneg_left h.cost hd
  have nn : 0 ≤ 7 * θ * n * c + x.error := add_nonneg (by positivity) h.error_nonneg
  have rest := mul_le_mul_of_nonneg_right cap nn
  have pay := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)
  unfold Packet.defect
  linarith only [cost,rest,h.width_budget,info,gain,pay,err]

def remainder (C : ℝ) (n : ℕ) := 8*(C+5*nine)/(3*(n:ℝ)^2) + ((4:ℝ)^n)⁻¹

theorem remainder_small {C τ : ℝ} (nn : 0 ≤ C) (pos : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, remainder C n ≤ τ * n := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((8*(C+5*nine)+1)/τ)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with n large h
  have bound := (div_le_iff₀' pos).mp (hk.trans (Nat.cast_le.mpr large))
  have high : (1:ℝ) ≤ n := by exact_mod_cast h
  have low : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ high
  have h₁ : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
  exact (add_le_add (div_le_self (show 0 ≤ 8*(C+5*nine) by have := nine_nonneg; positivity)
    (show 1 ≤ 3*(n:ℝ)^2 by linarith only [low])) (inv_le_one_of_one_le₀ h₁)).trans bound

end Shield

end CutOverlaps.History.Sets

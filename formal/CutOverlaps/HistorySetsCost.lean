import CutOverlaps.HistorySetsConnector

/-! The polynomial loss survives appending a fixed-length
connector. The target weight is measured at the resulting length. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

namespace Core
variable (c : Core F K)
include c

theorem append_cost (hs : 0 ≤ s) (L : ℕ) {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ E ⊆ level F n,
      C * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s →
      2 ≤ E.card ∧ ∀ u ∈ level F L,
        append E u ⊆ level F (n+L) ∧
        B * Z K F s (n+L) ≤ (((n+L:ℕ):ℝ)+1)^k * part (append E u) (scale K) s := by
  obtain ⟨D,hD,all⟩ := c.connector hs L
  have hz := c.Z_pos s L
  have pos := div_pos (mul_pos hD hC) hz
  refine ⟨_,pos,?_⟩
  filter_upwards [all,c.retained hs hC k] with n join count
  intro E sub gain
  refine ⟨count E sub gain,fun u hu => ⟨append_mem sub hu,?_⟩⟩
  have bound := join E sub u hu
  have live : 0 ≤ part (append E u) (scale K) s :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (scale_nonneg _ _) _
  calc
    _ ≤ D*C/Z K F s L * (Z K F s n * Z K F s L) :=
      mul_le_mul_of_nonneg_left (c.Z_submult hs n L) pos.le
    _ = D * (C * Z K F s n) := by field_simp
    _ ≤ D * (((n:ℝ)+1)^k * part E (scale K) s) :=
      mul_le_mul_of_nonneg_left gain hD.le
    _ = ((n:ℝ)+1)^k * (D * part E (scale K) s) := mul_left_comm _ _ _
    _ ≤ ((n:ℝ)+1)^k * part (append E u) (scale K) s :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by rw [Nat.cast_add]; linarith) _) live

end Core

end CutOverlaps.History.Sets

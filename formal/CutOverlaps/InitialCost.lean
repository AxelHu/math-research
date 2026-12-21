import CutOverlaps.PointDrift
import CutOverlaps.StableFloor

/-! A vanishing initial proportion of time indices can be
discarded before the fine-history comparison. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

def Short (m : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (m n:ℝ) ≤ n*ε

theorem Short.plus {m : ℕ → ℕ} (short : Short m) (N : ℕ) :
    Short (fun n => m n + N) := by
  intro ε he
  have pos := half_pos he
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((N:ℝ)/(ε/2)))
  filter_upwards [short _ pos,large] with n hn h
  rw [Nat.cast_add]
  linarith only [hn,(div_le_iff₀ pos).mp h]

theorem Short.charge {m : ℕ → ℕ} (short : Short m) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (m n:ℝ)*C ≤ n*ε := by
  have pos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [short _ (div_pos he pos)] with n hn
  rw [←mul_div_assoc] at hn
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 C) (Nat.cast_nonneg _)).trans
    ((le_div_iff₀ pos).mp hn)

theorem charge_initial (k n : ℕ) {f g : ℕ → ℝ} {C : ℝ} (pos : 0 ≤ C)
    (cap : ∀ i, f i ≤ C) (ge : ∀ i ≥ k, f i ≤ g i) :
    (∑ i ∈ Finset.range n, f i) ≤
      (∑ i ∈ Finset.range n, if i < k then 0 else g i) + k*C := by
  have count : (∑ i ∈ Finset.range n, if i < k then C else 0) ≤ k*C := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) pos
    exact (Finset.card_le_card (t := Finset.range k) (fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)).trans_eq (Finset.card_range _)
  refine le_trans ?_ (add_le_add le_rfl count)
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    by_cases h : i < k
    · simpa [h] using cap i
    simpa [h] using ge i (by omega)

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A)

theorem at_time (D : Cells (Path A)) (i : ℕ) (x : Path A) :
    score p.law univ (nextLetter A i) (Grid.moved D i) x =
      score p.law univ (words A 1) D (shift i x) :=
  pull_score (shift_preserving p i) _ _ _

theorem simultaneously {D : ℕ → Cells (Path A)} {f : Path A → ℝ} {N : ℕ}
    (h : ∀ i ≥ N, ∀ᵐ x ∂p.law, f x ≤ score p.law univ (words A 1) (D i) x) :
    ∀ᵐ x ∂p.law, ∀ i ≥ N, f (shift i x) ≤
      score p.law univ (nextLetter A i) (Grid.moved (D i) i) x := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : N ≤ i
  · filter_upwards [(shift_preserving p i).quasiMeasurePreserving.ae (h i hi)] with x hx
    intro _
    rw [at_time]
    exact hx
  exact ae_of_all _ fun _ hit => (hi hit).elim

end CutOverlaps.Information

import CutOverlaps.PlaceSelectBalancePool

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

def freq (w : List A) (a : A) : ℝ := w.count a / (w.length:ℝ)

theorem hits (w : List A) (a : A) : freq w a * w.length = w.count a := by
  by_cases e : w.length = 0
  · simp [List.length_eq_zero_iff.mp e]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr e)

theorem unit (w : List A) : freq w ∈ Set.Icc (0 : A → ℝ) 1 := by
  constructor
  · intro a
    change (0:ℝ) ≤ w.count a / (w.length:ℝ)
    positivity
  intro a
  change w.count a / (w.length:ℝ) ≤ 1
  exact div_le_one_of_le₀ (by exact_mod_cast List.count_le_length) (by positivity)

variable [Fintype A]

def energy (w : List A) := ∑ a : A, freq w a * (w.count a : ℝ)

theorem energy_nonneg (w : List A) : 0 ≤ energy w :=
  Finset.sum_nonneg (fun a _ => mul_nonneg ((unit w).1 a) (Nat.cast_nonneg _))

theorem energy_bound (w : List A) : energy w ≤ Fintype.card A * (w.length:ℝ) := by
  calc
    _ ≤ ∑ _a : A, (w.length:ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) ((unit w).2 a)).trans
        (by exact_mod_cast List.count_le_length)
    _ = _ := by simp

theorem energy_perm (e : u.Perm w) : energy u = energy w := by
  simp only [energy,freq,e.length_eq,List.perm_iff_count.mp e]

omit [Fintype A] in
theorem identity (w : List A) (a : A) (p : ℝ) :
    freq w a * (w.count a : ℝ) - 2*p*w.count a + p^2*w.length =
      (freq w a - p)^2*w.length := by
  rw [←hits w a]
  ring

end Balance

end CutOverlaps.History.Sets.Guard

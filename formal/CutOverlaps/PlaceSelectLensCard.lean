import CutOverlaps.PlaceSelectLensPolar
import CutOverlaps.PacketGainAngleCards

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y Z : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
  [MeasurableSpace Y] {D C : ℝ} {N B : ℕ}

omit [MeasurableSingletonClass Γ] [Fintype Γ] in
theorem pair_card (a b : Cells Γ) :
    (a.pair b).parts.card ≤ a.parts.card * b.parts.card := by
  let f := fun z : Set Γ × Set Γ => z.1 ∩ z.2
  let L := a.parts ×ˢ b.parts
  have sub : (a.pair b).parts ⊆ L.image f := by
    intro t ht
    obtain ⟨x,rfl⟩ := (a.pair b).finite.mem_toFinset.mp ht
    exact Finset.mem_image.mpr ⟨(a.atPoint x,b.atPoint x),Finset.mem_product.mpr
      ⟨a.finite.mem_toFinset.mpr (mem_range_self x),b.finite.mem_toFinset.mpr (mem_range_self x)⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

theorem scalar_budget (f : Γ → ℝ) (nn : 0 ≤ C) (bound : ∀ g, |f g| ≤ C) :
    (scalar N f).parts.card * period N ≤ 2*C+3 := by
  have pos := period_pos N
  let K := ⌈C/period N⌉₊
  have h : C ≤ K * period N := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have cap := scalar_card f (fun g => (bound g).trans h)
  have upper : (K:ℝ) * period N < C+period N := by
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ C/period N)
    have sharp := mul_lt_mul_of_pos_right le pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at sharp
    exact sharp
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) pos.le).trans ?_
  push_cast
  linarith only [upper,Probe.period_le_one N]

theorem polar_card (f : Γ → ℂ) (shape : D = 1 ∨ D = 2) (nn : 0 ≤ C)
    (bound : ∀ g, |radial (f g)| ≤ C) :
    (polar D N f).parts.card * tolerance (D*N) ≤ (2*C+3)*11 := by
  have radial_fee := scalar_budget (N := N) (radial ∘ f) nn bound
  rcases shape with rfl|rfl
  · rw [polar_one,one_mul]
    exact radial_fee.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  have arg_fee := scalar_budget (N := N) (Complex.arg ∘ f) (by norm_num : (0:ℝ) ≤ 4)
    (fun g => (Complex.abs_arg_le_pi (f g)).trans Real.pi_lt_four.le)
  rw [polar_two,two_mul,Grid.tolerance_add]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pair_card _ _)) (mul_nonneg (period_pos _).le (period_pos _).le)).trans ?_
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact (mul_le_mul radial_fee arg_fee (mul_nonneg (Nat.cast_nonneg _) (period_pos _).le)
    (by positivity)).trans_eq (by norm_num)

end Lens

end CutOverlaps.History.Sets

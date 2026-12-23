import CutOverlaps.ClockPacketVector
import CutOverlaps.ClockPacketPay

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {d u k L : ℕ}
    {P Q R : Cells Ω} {g : Ω → Fin d → ℝ}

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem binary_price (a : ℕ) : bits (1/((2^a:ℕ):ℝ)) = (a:ℝ) := by
  rw [bits,one_div,Real.log_inv,neg_neg,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    mul_div_cancel_right₀ _ log_two_pos.ne']

theorem Inspect.limited (read : Inspect P Q g (u+k)) (r : R.refines P)
    (wide : ∀ x y, y ∈ R.atPoint x → ∀ i, |g x i - g y i| ≤ period u) :
    entropy μ univ Q R ≤ (k+2:ℝ)*d := by
  have bound := (vector_list read r wide).price μ (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul,binary_price,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at bound
  exact bound

theorem Inspect.except {t a : ℕ} {T : Set Ω}
    (read : Inspect P Q g (u+k)) (sub : u+k=t+a)
    (meas : MeasurableSet T)
    (wide : ∀ x y, y ∈ P.atPoint x → ∀ i, |g x i - g y i| ≤ period u)
    (small : ∀ x ∈ T, ∀ y ∈ T, y ∈ P.atPoint x → ∀ i, |g x i - g y i| ≤ period t) :
    entropy μ univ Q P ≤ (a+2:ℝ)*d + (1 + μ.real Tᶜ * ((k+2:ℝ)*d)) := by
  have all := vector_list read (show P.refines P from fun _ => Subset.rfl) wide
  have z := except_relative μ meas Q P (by positivity) all ((a+2:ℝ)*d)
  rw [binary_price,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at z
  apply z
  rw [sub] at read
  refine read.limited μ (fst _ _) ?_
  intro x y h i
  by_cases hx : x ∈ T
  · exact small x hx y ((backup_good meas Q hx).mp h.2) h.1 i
  exact (read.range (backup_bad meas Q hx h.2) i).trans
    (tolerance_anti (by exact_mod_cast Nat.le_add_right t a))

end DistinctPressure.PacketGain.Clock

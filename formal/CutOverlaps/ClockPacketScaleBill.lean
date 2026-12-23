import CutOverlaps.ClockPacketExceptional

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical

theorem split_period (j k : ℕ) : period (j+k) = period j * period k := by
  simp only [period,tolerance_nat,pow_add]

theorem shift_period {k j : ℕ} (le : j ≤ k) :
    (2:ℝ)^j * period k = period (k-j) := by
  conv => lhs; rhs; arg 1; rw [← Nat.add_sub_of_le le]
  rw [split_period,←mul_assoc,period,tolerance_nat,one_div,inv_pow,mul_inv_cancel₀ (by positivity),
    one_mul]

theorem digit_jump {u k : ℕ} {x y : ℝ} (h : |x-y| ≤ period u) :
    digit (u+k) 0 x ≤ digit (u+k) 0 y + ↑(2^k:ℕ) := by
  have e : period u = ((2^k:ℕ):ℝ) * period (u+k) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,shift_period (Nat.le_add_left k u),Nat.add_sub_cancel]
  have gt : (digit (u+k) 0 x:ℝ) < digit (u+k) 0 y + ((2^k:ℕ):ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ (period_pos (u+k)).le
    linarith only [e,(abs_le.mp h).2,Phase.lower (u+k) 0 x,Phase.upper (u+k) 0 y]
  have gt' : digit (u+k) 0 x < digit (u+k) 0 y + ↑(2^k:ℕ) + 1 := by exact_mod_cast gt
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {T : Set Ω} {Y R : Cells Ω} {g : Ω → ℝ}

theorem digit_list (u k : ℕ)
    (read : ∀ x y, y ∈ Y.atPoint x ↔ digit (u+k) 0 (g y) = digit (u+k) 0 (g x))
    (wide : ∀ x y, y ∈ R.atPoint x → |g x - g y| ≤ period u) :
    Lists Y R (2^(k+2)) := by
  intro x
  let d z := digit (u+k) 0 (g z)
  let a : ℤ := d x - ↑(2^k:ℕ)
  let part (i : Fin (2^(k+2))) := {z | d z = a + i.val}
  refine ⟨Finset.univ.image part,Finset.card_image_le.trans (by simp),?_⟩
  intro y hy
  have h := wide x y hy
  have low : d x ≤ d y + ↑(2^k:ℕ) := digit_jump h
  rw [abs_sub_comm] at h
  have high : d y ≤ d x + ↑(2^k:ℕ) := digit_jump h
  have p : 0 < (2:ℕ)^k := by positivity
  let i : Fin (2^(k+2)) := ⟨(d y-a).toNat,by
    dsimp only [a]
    rw [pow_add]
    change _ < (2:ℕ)^k * 4
    omega⟩
  have hit : a + (i.val:ℤ) = d y := by dsimp only [i,a]; omega
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  unfold part
  rw [hit]
  exact Set.ext fun _ => (read y _).symm

theorem local_cost (μ : Measure Ω) [IsProbabilityMeasure μ] (mT : MeasurableSet T)
    (u k : ℕ) (read : ∀ x y, y ∈ Y.atPoint x ↔ digit (u+k) 0 (g y) = digit (u+k) 0 (g x))
    (wide : ∀ x y, y ∈ R.atPoint x → |g x - g y| ≤ period u)
    (near : ∀ x ∈ T, ∀ y ∈ T, y ∈ R.atPoint x → |g x - g y| ≤ period (u+k)) :
    entropy μ univ Y R ≤ three + (1 + μ.real Tᶜ * (k+2)) := by
  have b : bits (1/((2^(k+2):ℕ):ℝ)) = k+2 := by
    rw [bits,one_div,Real.log_inv,neg_neg,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
      mul_div_cancel_right₀ _ log_two_pos.ne',Nat.cast_add,Nat.cast_ofNat]
  rw [←b]
  apply except_relative μ mT Y R (by positivity) (digit_list u k read wide)
  refine fixed_bill μ read ?_
  intro x y hit
  by_cases hx : x ∈ T
  · exact near x hx y ((backup_good mT Y hx).mp hit.2) hit.1
  exact Phase.close ((read x y).mp (backup_bad mT Y hx hit.2)).symm

end DistinctPressure.PacketGain.Clock

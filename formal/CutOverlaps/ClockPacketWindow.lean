import CutOverlaps.ClockPacketNeighbors

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

theorem adjacent {u v i : ℕ} {x y : ℝ} (hi : i < 2^v)
    (h : digit (u+v) 0 x + (i:ℤ) - ↑(2^v:ℕ) < digit (u+v) 0 y ∧
         digit (u+v) 0 y ≤ digit (u+v) 0 x + i) :
    |x-y| ≤ period u := by
  let a := digit (u+v) 0 x
  let b := digit (u+v) 0 y
  have e : ((2^v:ℕ):ℝ) * period (u+v) = period u := by
    rw [Nat.cast_pow,Nat.cast_ofNat,shift_period (Nat.le_add_left v u),Nat.add_sub_cancel]
  have left : (a:ℝ) + 1 ≤ b + ((2^v:ℕ):ℝ) := by
    exact_mod_cast (show a+1 ≤ b + (↑(2^v:ℕ):ℤ) by unfold a b; omega)
  have right : (b:ℝ) + 1 ≤ a + ((2^v:ℕ):ℝ) := by
    exact_mod_cast (show b+1 ≤ a + (↑(2^v:ℕ):ℤ) by unfold a b; omega)
  have h₁ := mul_le_mul_of_nonneg_right left (period_pos (u+v)).le
  have h₂ := mul_le_mul_of_nonneg_right right (period_pos (u+v)).le
  unfold a b at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [e,h₂,Phase.upper (u+v) 0 y,Phase.lower (u+v) 0 x],
    by linarith only [e,h₁,Phase.upper (u+v) 0 x,Phase.lower (u+v) 0 y]⟩

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c f : X → ℤ)

theorem window_three (d : ℕ) (x : X)
    (near : ∀ i < d, ∀ y ∈ Step.window f d (f x+i), c y ≤ c x+1 ∧ c x ≤ c y+1)
    (live : 0 < μ.real ((Dictionary.label f).atPoint x))
    (active : 0 < μ.real ((Dictionary.label c).atPoint x))
    (i : ℕ) (hi : i < d) :
    Real.log (Step.mass μ f d (f x+i)) - Real.log (μ.real {y | c y = c x}) ≤
      ratio μ c (-1) x + ratio μ c 0 x + ratio μ c 1 x := by
  let E (b : ℤ) := {y | c y = c x + b}
  have p : 0 < μ.real {y | c y = c x} := active
  have cap : Step.mass μ f d (f x+i) ≤ μ.real (E (-1)) + μ.real (E 0) + μ.real (E 1) := by
    have incl : Step.window f d (f x+i) ⊆ (E (-1) ∪ E 0) ∪ E 1 := by
      intro y hy
      have H := near i hi y hy
      simp only [E,mem_union,mem_setOf_eq]
      omega
    exact (measureReal_mono incl).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  have pos := Step.mass_live μ f hi live
  rw [← Real.log_div pos.ne' p.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos pos p)).trans ((sub_le_self _ zero_le_one).trans ?_)
  unfold ratio
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right cap p.le

end DistinctPressure.PacketGain.Clock

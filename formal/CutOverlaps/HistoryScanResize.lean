import CutOverlaps.HistoryScanFee

/-! Shift the grid on the sampled coordinates algebraically.
This reuses the finite vector/list bound without an ambient
unit-square hypothesis. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Inspect)
variable {O : Type*} [MeasurableSpace O] {v d a b : ℕ}
    {P Q : Cells O} {g : O → Fin d → ℝ}

theorem resize (t v : ℕ) (x : ℝ) :
    digit (v+t) 0 (period t*x) = digit v 0 x := by
  rw [digit,digit,add_zero,add_zero,Clock.split_period,mul_comm (period v),
    mul_div_mul_left _ _ (period_pos t).ne']

theorem resize_bound {x y : ℝ} {t v k : ℕ} (le : k ≤ v+t)
    (h : |x-y| ≤ 2^k*period v) :
    |period t*x-period t*y| ≤ period (v+t-k) := by
  rw [←mul_sub,abs_mul,abs_of_pos (period_pos _)]
  refine (mul_le_mul_of_nonneg_left h (period_pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_comm (period t),←Clock.split_period,Clock.shift_period le]

theorem vector_fee (μ : Measure O) [IsProbabilityMeasure μ] (read : Inspect P Q g v)
    {T : Set O} (hT : MeasurableSet T)
    (all : ∀ x y, y ∈ P.atPoint x → ∀ i, |g x i-g y i| ≤ 2^a * period v)
    (good : ∀ x ∈ T, ∀ y ∈ T, y ∈ P.atPoint x → ∀ i, |g x i-g y i| ≤ 2^b * period v) :
    entropy μ univ Q P ≤ ((b:ℝ)+2)*d + (1+μ.real Tᶜ*(((a:ℝ)+2)*d)) := by
  let t := a+b
  have la : a ≤ v+t := by unfold t;omega
  have lb : b ≤ v+t := by unfold t;omega
  let G (x : O) (i : Fin d) := period t*g x i
  have scaled : Inspect P Q G (v+t-a+a) := by
    rw [Nat.sub_add_cancel la]
    intro x y
    simpa only [G,resize] using (read x y)
  exact scaled.except μ (show v+t-a+a = v+t-b+b by omega) hT
    (fun x y h i => resize_bound la (all x y h i))
    (fun x hx y hy h i => resize_bound lb (good x hx y hy h i))


end CutOverlaps.History.Sets.Scan

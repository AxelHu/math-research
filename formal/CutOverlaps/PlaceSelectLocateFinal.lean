import CutOverlaps.PlaceSelectLocateSample

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}


variable {s w ζ : ℝ}

theorem gaps (pos : 0 ≤ s) (order : s ≤ t) (start : (n:ℝ)*n ≤ Scale.resolution s)
    (step : Scale.resolution s * ((n:ℝ)*n) ≤ Scale.resolution t)
    (last : 4*Scale.resolution t ≤ Scale.resolution w) :
    Gaps n s t (depth w) := by
  refine ⟨pos,order,start,step,?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [depth_le (pos.trans order),depth_ge w,start,Scale.resolution_mono order,
    Scale.resolution_pos t,last]

theorem single (live : 2 ≤ n) (i : ℕ) :
    let x := Defect.resolution n i
    Gaps n (x/8) (x/4) (depth (x/2)) := by
  intro x
  have nn : 0 ≤ x := by unfold x Defect.resolution; positivity
  have step : (n:ℝ)*n ≤ Scale.resolution (x/8) := quadratic n i
  have large : (2:ℝ) ≤ n := by exact_mod_cast live
  refine gaps (by linarith) (by linarith) step ?_ ?_
  · rw [show x/4 = 2*(x/8) by ring,Scale.resolution_square,sq]
    exact mul_le_mul_of_nonneg_left step (Scale.resolution_pos _).le
  rw [show x/2 = 2*(x/4) by ring,Scale.resolution_square,sq]
  apply mul_le_mul_of_nonneg_right _ (Scale.resolution_pos _).le
  exact le_trans (by nlinarith only [large] : 4 ≤ (n:ℝ)*n) (step.trans
    (Scale.resolution_mono (by linarith)))

theorem row (pos : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      let m := n*⌈x^2⌉₊
      Gaps m ((2+ζ)*x) ((2+2*ζ)*x) (depth ((2+5*ζ)*x)) ∧
      ⌈(2+2*ζ)*x⌉₊ ≤ 3*m ∧ m*m ≤ depth x := by
  obtain ⟨x₀,K⟩ := eventually_atTop.1 (LongRow.large_power pos)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max x₀ (2/ζ)))] with n big large
  intro x hn m
  have mk := LongRow.rows_bound big hn
  have hx := (Nat.cast_nonneg _).trans hn
  have gap := (div_le_iff₀' pos).mp ((le_max_right _ _).trans (large.trans hn))
  have small : ζ*x ≤ x := mul_le_of_le_one_left hx (by linarith only [tiny])
  have cost : (m:ℝ)*m ≤ Scale.resolution (ζ*x) := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) mk.2).trans ?_
    rw [←pow_add]
    exact K x ((le_max_left _ _).trans (large.trans hn))
  obtain ⟨_,lo,order,step,last⟩ := LongRow.subscale pos gap
  refine ⟨gaps (by linarith only [lo,gap]) order
    (cost.trans (Scale.resolution_mono lo)) ?_ last,Nat.ceil_le.mpr ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left cost (Scale.resolution_pos _).le).trans_eq step
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    have low : x ≤ (m:ℝ) := mk.1
    linarith only [low,mul_le_mul_of_nonneg_right tiny.le hx,hx]
  have le := cost.trans ((Scale.resolution_mono small).trans (depth_ge x))
  exact_mod_cast le

end Locate

end CutOverlaps.History.Sets

import CutOverlaps.ClockPacketDeficit
import CutOverlaps.StepTranslate
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

structure Test (r : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 < r
  bound : ∀ x, |g x| ≤ 2
  speed : ∀ x y, |g x-g y| * r ≤ |x-y|

theorem continuous_of_speed {r : ℝ} {g : ℝ → ℝ} (pr : 0 < r)
    (h : ∀ x y, |g x-g y| * r ≤ |x-y|) : Continuous g := by
  have lip : LipschitzWith ⟨r⁻¹,by positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_mk,Real.dist_eq,Real.dist_eq,
      mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ pr).mpr (h x y)
  exact lip.continuous

theorem Test.continuous {r : ℝ} {g : ℝ → ℝ} (t : Test r g) : Continuous g :=
  continuous_of_speed t.pos t.speed

theorem rounding (L : ℕ) (x : ℝ) : |x - (digit L 0 x:ℝ) * period L| ≤ period L := by
  rw [abs_of_nonneg (sub_nonneg.mpr (by simpa using Phase.lower L 0 x))]
  linarith only [Phase.upper L 0 x]

theorem physical {L k : ℕ} (ok : k ≤ L) {f : ℤ → ℝ} (p : Step.Probe (2^k) f) :
    ∃ g : ℝ → ℝ, Test (period (L-k)) g ∧
      ∀ z : ℤ, g (z * period L) = f z := by
  let t : ℤ → ℝ := fun z => z * period L
  let a : ℝ → ℝ := fun x => f (digit L 0 x)
  have eq (z) : a (t z) = f z := by
    unfold a t digit
    rw [add_zero,mul_div_cancel_right₀ _ (period_pos _).ne',Int.floor_intCast]
  let r := period (L-k)
  have pr : 0 < r := period_pos _
  have speed : LipschitzOnWith ⟨r⁻¹,by positivity⟩ a (range t) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [eq,eq,NNReal.coe_mk,Real.dist_eq,Real.dist_eq,
      mul_comm,←div_eq_mul_inv,le_div_iff₀ pr]
    have h := mul_le_mul_of_nonneg_right (p.2 i j) (period_pos L).le
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_assoc,shift_period ok] at h
    unfold t
    rw [←sub_mul,abs_mul,abs_of_pos (period_pos _)]
    exact h
  obtain ⟨g,lip,hg⟩ := speed.extend_real
  have read (z : ℤ) : g (t z) = f z := (hg (mem_range_self z)).symm.trans (eq z)
  have speed' (x y : ℝ) : |g x-g y| * r ≤ |x-y| := by
    have h := lip.dist_le_mul x y
    rwa [NNReal.coe_mk,Real.dist_eq,Real.dist_eq,
      mul_comm,←div_eq_mul_inv,le_div_iff₀ pr] at h
  refine ⟨g,⟨pr,?_,speed'⟩,read⟩
  intro x
  let z := digit L 0 x
  have b : period L ≤ r := tolerance_anti (by exact_mod_cast Nat.sub_le L k)
  have diff := (speed' x (t z)).trans ((rounding L x).trans b)
  rw [read] at diff
  have le : |g x-f z| ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) pr
  exact abs_le.mpr ⟨by linarith [(abs_le.mp le).1,(p.1 z).1],
    by linarith [(abs_le.mp le).2,(p.1 z).2]⟩

end DistinctPressure.PacketGain.Clock

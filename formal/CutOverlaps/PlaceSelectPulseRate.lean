import CutOverlaps.PlaceSelectPulseCover

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem average {M : Type*} [Monoid M] (p : Law A) (f : A → M)
    {Z O C : ℝ} (bound : ∀ m : ℕ, (m:ℝ)*Z ≤ p.cost f (n*(m+1)) +
      (m+1:ℝ)*O + C) : Z ≤ n*p.rate f + O := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have go : Tendsto (fun m : ℕ => n*(m+1)) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => le_trans (Nat.le_succ m)
      (Nat.le_mul_of_pos_left _ (NeZero.pos n))) tendsto_id
  have err : Tendsto (fun m : ℕ => (C+Z)/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have limit := ((((p.limit f).comp go).const_mul (n:ℝ)).add_const O).add err
  rw [add_zero] at limit
  apply ge_of_tendsto' limit
  intro m
  change Z ≤ n * (p.cost f (n*(m+1)) / (↑(n*(m+1):ℕ) : ℝ)) + O + (C+Z)/((m:ℝ)+1)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,←mul_div_assoc,mul_div_mul_left _ _ hn.ne']
  have h1 : (0:ℝ) < m+1 := by positivity
  field_simp
  linarith [bound m]

end Pulse
end Variation

end CutOverlaps.History.Sets

import CutOverlaps.PacketGainSampleRows
import CutOverlaps.PacketGainSamplePrepared
import CutOverlaps.PacketGainGuardGoal

/-! In the reused branch the logarithmic dilation count grows
like √n, while the clock count remains a fixed fraction of n. -/
noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {D : ℕ → Type} {q : ℕ → Source K} {n : ℕ → ℕ}
    {lab : ∀ i, (q i).A → D i} {N F : ℕ} {δ τ θ : ℝ} {f g : σ}
namespace Stage

theorem three_rows (geom : Geometry G K f g) (tol : 0 < τ)
    (grow : Tendsto n atTop atTop) (part : 0 < θ) (small : θ ≤ 1) (pos : 0 < N)
    (prepared : ∀ᶠ i in atTop, Clock.Prepared G (q i) f g N (n i)
      (Nat.sqrt (n i)) (portion θ (n i)))
    (posterior : ∀ᶠ i in atTop, ∀ {l : ℕ} (R : Word (q i).A l → ℕ),
      Clock.report (q i) R (F*l*n i) → Clock.FromRight (q i) (lab i) R (δ*l*n i)) :
    RowChecks q n lab δ τ := by
  obtain ⟨J,j⟩ := portion_ratio part
  have lim : Tendsto (Nat.sqrt ∘ n) atTop atTop :=
    tendsto_atTop.2 fun b => (grow.eventually (eventually_ge_atTop (b*b))).mono
      fun _ hi => Nat.le_sqrt.mpr hi
  have bound : ∀ᶠ i in atTop, portion θ (n i) ≤ N*n i :=
    Eventually.of_forall fun i => (portion_le small _).trans (Nat.le_mul_of_pos_left _ pos)
  have rows := geom N n (Nat.sqrt ∘ n) (portion θ ∘ n) q grow lim
    ⟨J,Eventually.of_forall fun i => j (n i)⟩ bound prepared F (τ/5) (by positivity)
  exact row_checks tol.le le_rfl rows posterior

end Stage
end DistinctPressure.PacketGain

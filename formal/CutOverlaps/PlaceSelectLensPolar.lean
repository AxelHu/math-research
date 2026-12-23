import CutOverlaps.PacketGainListCover
import CutOverlaps.PlaneBands

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
  [MeasurableSpace Y] {D : ℝ} {N : ℕ}

/-- The probe observes base-two log modulus in either dimension, and
also the principal argument for the two-dimensional branch. -/
def polar (D : ℝ) (N : ℕ) (f : Γ → ℂ) : Cells Γ :=
  if D = 2 then (scalar N (radial ∘ f)).pair (scalar N (Complex.arg ∘ f))
  else scalar N (radial ∘ f)

theorem polar_one (N : ℕ) (f : Γ → ℂ) : polar 1 N f = scalar N (radial ∘ f) :=
  if_neg (by norm_num)

theorem polar_two (N : ℕ) (f : Γ → ℂ) :
    polar 2 N f = (scalar N (radial ∘ f)).pair (scalar N (Complex.arg ∘ f)) :=
  if_pos rfl

theorem polar_meas (f : Y → Γ → ℂ) (meas : ∀ g, Measurable (fun y => f y g))
    (g h : Γ) : MeasurableSet {y | h ∈ (polar D N (f y)).atPoint g} := by
  have r := scalar_meas N (fun y => radial ∘ f y)
    (fun j => (meas j).norm.log.div_const _) g h
  by_cases two : D = 2
  · subst D
    simp only [polar_two]
    exact r.inter (scalar_meas N (fun y => Complex.arg ∘ f y)
      (fun j => Complex.measurable_arg.comp (meas j)) g h)
  simpa only [polar,if_neg two] using r

end Lens

end CutOverlaps.History.Sets

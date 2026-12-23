import CutOverlaps.HistoryDiskSelect

/-! Actual markers from the two complex normal forms, for every
large common length and before the exterior precision is chosen. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

variable {κ : ℕ → ℕ} {s : ℕ}

def Selected (φ : A → ℂ → ℂ) (I : Set ℂ) (a : ℕ → List A)
    (B : Fin s → List A) (b E : ℕ) : Prop :=
  ∀ H : ℕ, ∃ T : ℕ, ∀ᶠ m : ℕ in atTop, Nonempty (Window φ I (a m) B m b E H T)

theorem markers (p : Normal F K D I V i q)
    (growth : ∃ v : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ v*κ m) (s b E : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∃ B : Fin s → List A, (∀ j, (B j).length = J) ∧
      Function.Injective B ∧ Selected φ I (fun m => List.replicate (κ m) i) B b E := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨g⟩ := ground p
  obtain ⟨P,wide⟩ := g.image_rate b
  have fast : Cylinder.Fast (fun m => ‖q^(κ m)‖) := by
    simp only [norm_pow]
    exact Cylinder.fast growth p.pos.le p.small
  obtain ⟨d,pd,early⟩ := fast.2 (E+1+1)
  filter_upwards [Direct.markers g.base d s] with J chosen
  obtain ⟨B,len,inj,_,id⟩ := chosen
  obtain ⟨j,M,det⟩ := id (Recovery.order s s) (Recovery.unique le_rfl)
    (fun j => (Recovery.entries le_rfl j).mpr j.isLt)
  have read : Circle.Detects (fun i => g.mark (B i)) d j M := det
  obtain ⟨L,hd,late⟩ := fast.more (Circle.fine j E P+1) d
  exact ⟨B,len,inj,g.windows growth len wide read pd hd early late⟩

end CutOverlaps.History.Disks

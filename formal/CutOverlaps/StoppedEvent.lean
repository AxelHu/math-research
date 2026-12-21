import CutOverlaps.StopWindow
import CutOverlaps.StopBudget

/-! A stopped prefix event is the ordinary prefix cylinder. Its
conditional continuation bounds apply without an optional-time
correction. Failed-level counts are finite-prefix observables. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Continuations
open Phase

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {β : ℝ} {x : Path A} {u b : ℕ}

theorem prefix_identical (done : scale g Z x b ≤ β*period u) {y : Path A}
    (same : block 0 (stop (scale g Z x) β u) x = block 0 (stop (scale g Z x) β u) y) :
    stop (scale g Z x) β u = stop (scale g Z y) β u :=
  first_seen (scale g Z) β (stopped done).2.1 fun i h => (scale_depends g Z i).longer h same

def stoppedWord (g : A → 𝕜 → 𝕜) (Z : Set 𝕜) (β : ℝ) (u : ℕ) (x : Path A) :=
  {y : Path A | stop (scale g Z y) β u = stop (scale g Z x) β u ∧
    block 0 (stop (scale g Z x) β u) y = block 0 (stop (scale g Z x) β u) x}

theorem stopped_cylinder (done : scale g Z x b ≤ β*period u) :
    stoppedWord g Z β u x = cylinder 0 (block 0 (stop (scale g Z x) β u) x) := by
  ext y
  exact ⟨fun h => h.2,fun h => ⟨(prefix_identical done (y := y) (Eq.symm h)).symm,h⟩⟩

variable [MeasurableSpace A] (p : Process A) {a : ℕ} {κ : ℝ} {U : Finset ℕ}

theorem at_stop (done : scale g Z x b ≤ β*period u)
    (test : u ∈ U) (ok : u ∉ failures p a κ (scale g Z x) β U x)
    (v : Word A a) :
    κ * p.law.real (stoppedWord g Z β u x) ≤
      p.law.real (stoppedWord g Z β u x ∩ cylinder (stop (scale g Z x) β u) v) := by
  have good : p.good a κ (block 0 (stop (scale g Z x) β u) x) :=
    by
      by_contra h
      exact ok (Finset.mem_filter.mpr ⟨test,h⟩)
  rw [stopped_cylinder done]
  exact good v

theorem failed_depends (a : ℕ) (κ : ℝ) (U : Finset ℕ)
    (window : ∀ x : Path A, ∀ u ∈ U, scale g Z x b ≤ β*period u) :
    Depends b (fun x => ((failures p a κ (scale g Z x) β U x).card:ℝ)) := by
  intro x y eq
  have same : failures p a κ (scale g Z x) β U x = failures p a κ (scale g Z y) β U y := by
    apply Finset.filter_congr
    intro u hu
    have agree := stop_depends g Z (fun z => window z u hu) eq
    have seen := shorter_prefix (stopped (window x u hu)).1 eq
    change stop (scale g Z x) β u = stop (scale g Z y) β u at agree
    rw [←agree,seen]
  exact congrArg (fun T : Finset ℕ => (T.card:ℝ)) same

end CutOverlaps.Continuations

import CutOverlaps.HistoryOrientRepresents

/-! Uniform transfer to the actual polar label in both dimensions. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

open DistinctPressure.PacketGain.Probe (scalar)
open Angles (radial)
variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
  (μ : Measure E) [IsProbabilityMeasure μ] {C η : ℝ}

variable (P : Cells E) (f t d : E → ℂ)
    (fixed : ∀ x y, y ∈ P.atPoint x → t y = t x)
    (bound : ∀ x, |(f x+t x).im| ≤ C)
    (near : ∀ x, ∃ w, Represents D w (d x) ∧ dist w (f x+t x) ≤ period N)


include fixed bound near in
theorem principal (two : D = 2) :
    entropy μ univ (Dictionary.label (fun x => planeBin N (f x))) P ≤
      entropy μ univ (Lens.polar D N d) P + PlaneGain.surcharge ⌈C + 5⌉₊ := by
  refine PlaneGain.transfer (MeasurePreserving.id μ) (Lens.polar D N d) P P
    (fun _ => Subset.rfl) f (Complex.log ∘ d) ?_ t fixed ?_
  · rw [two,Lens.polar_two]
    intro x y hy
    exact PlaneGain.of_polar (Phase.close (congrFun hy.1 ())) (Phase.close (congrFun hy.2 ()))
  intro x
  obtain ⟨w,hw,close⟩ := near x
  obtain ⟨k,lim,good⟩ := PlaneGain.turns (close.trans (Jet.unit _)) (bound x)
  rw [hw.2 (by rw [two];norm_num)] at good
  exact ⟨k,lim,good.trans close⟩

def paid (C η : ℝ) (N : ℕ) :=
  max (PlaneGain.surcharge ⌈C+5⌉₊) (PlaneGain.surcharge 0 - bits (2*C+4)) ≤ η/2*N

theorem eventually_paid (C : ℝ) (pos : 0 < η) : ∀ᶠ N in atTop, paid C η N := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos pos)
  exact h.eventually (eventually_ge_atTop _)

include fixed bound near in
theorem polar_transfer (nn : 0 ≤ C) (dim : D = 1 ∨ D = 2) (price : paid C η N)
    (input : (2-η/2)*N ≤ entropy μ univ
      (Dictionary.label (fun x => planeBin N (f x))) P) :
    (D-η)*N ≤ entropy μ univ (Lens.polar D N d) P := by
  rcases max_le_iff.mp price with ⟨a,b⟩
  rcases dim with one|two
  · rw [one,Lens.polar_one]
    have h := input.trans (auxiliary μ P f t d fixed bound near nn)
    linarith only [h,b]
  have h := input.trans (principal μ P f t d fixed bound near two)
  rw [two] at h ⊢
  linarith only [h,a]

end CutOverlaps.History.Oriented

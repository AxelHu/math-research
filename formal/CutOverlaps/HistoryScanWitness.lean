import CutOverlaps.HistoryScanProbeLaw
import CutOverlaps.HistoryScanLevels

/-! The scalar branch is embedded by ignoring the imaginary
coordinate. Thus every physical translation respects the
real axis whenever the nominal dimension is one. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

open Step.Plane

def Good (φ : A → ℂ → ℂ) (D η : ℝ) (j : ℕ) : Prop :=
  ∃ (a : ℂ) (g : ℂ → ℝ), ‖a‖ = period j ∧ (D = 1 → a.im = 0) ∧ Test (period j) g ∧
    η ≤ ∫ x, move a g (q.point φ x) ∂q.paths

theorem lattice_axis {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] (μ : Measure B) [IsProbabilityMeasure μ] (y : B → GridPoint)
    {d : ℕ} (hd : 0 < d) :
    ∃ f : GridPoint → ℝ, Step.Plane.Probe d f ∧
      Step.contrast μ (fun x => (y x).1) d ≤
        response μ y f (d,0) - response μ y f 0 := by
  let z (x : B) := (y x).1
  let f := Step.test μ z d
  have h : Step.Probe d f := ⟨Step.test_mem μ z hd,Step.test_dist μ z hd⟩
  refine ⟨fun t => f t.1,⟨fun t => h.1 t.1,?_⟩,?_⟩
  · intro a b
    exact (h.2 a.1 b.1).trans (le_add_of_nonneg_right (abs_nonneg ((a.2:ℝ)-b.2)))
  exact le_rfl

theorem lattice (L k : ℕ) :
    let y := fun x => pairDigit L (samplePoint q p L x)
    ∃ (b : GridPoint) (f : GridPoint → ℝ), Step.Plane.Probe (2^k) f ∧
      (b = ((↑(2^k:ℕ):ℤ),0) ∨ D ≠ 1 ∧ b = (0,(↑(2^k:ℕ):ℤ))) ∧
      oscillation q p L k ≤ response (sampleLaw q p L) y f b - response (sampleLaw q p L) y f 0 := by
  intro y
  by_cases eq : D = 1
  · obtain ⟨f,hf,h⟩ := lattice_axis (sampleLaw q p L) y (d := 2^k) (by positivity)
    refine ⟨((↑(2^k:ℕ):ℤ),0),f,hf,Or.inl rfl,?_⟩
    rw [oscillation,if_pos eq]
    exact h
  have h : oscillation q p L k ≤ contrast (sampleLaw q p L) y (2^k) := by
    rw [oscillation,if_neg eq]
  obtain ⟨f,hf,h₁|h₂⟩ := Step.Plane.has_probe (sampleLaw q p L) y (d:=2^k) (by positivity) h
  · exact ⟨((↑(2^k:ℕ):ℤ),0),f,hf,Or.inl rfl,h₁⟩
  exact ⟨(0,(↑(2^k:ℕ):ℤ)),f,hf,Or.inr ⟨eq,rfl⟩,h₂⟩

theorem detect {L k : ℕ} (ok : k ≤ L) {η : ℝ}
    (large : 2*η ≤ oscillation q p L k) (fine : 8*period k ≤ η) :
    Good q φ D η (L-k) := by
  obtain ⟨b,f,t,dir,high⟩ := lattice q p L k
  obtain ⟨g,tg,read⟩ := physical ok t
  have h := high.trans (probe_transfer q p ok tg read b)
  have norm : ‖anchor L b‖ = period (L-k) := by
    have mesh : (2:ℝ)^k * period L = period (L-k) := Clock.shift_period ok
    rcases dir with rfl|⟨_,rfl⟩
    · rw [show anchor L ((↑(2^k:ℕ):ℤ),0) = ((period (L-k):ℝ):ℂ) by
        apply Complex.ext <;> simp [anchor,mesh],Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (period_pos _)]
    rw [show anchor L (0,(↑(2^k:ℕ):ℤ)) = ((period (L-k):ℝ):ℂ)*Complex.I by
      apply Complex.ext <;> simp [anchor,mesh],norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (period_pos _)]
  refine ⟨anchor L b,fun x => g (x+offset q p),norm,?_,
    ⟨tg.pos,fun _ => tg.bound _,fun x y => by
      simpa only [dist_add_right] using tg.speed (x+offset q p) (y+offset q p)⟩,?_⟩
  · intro one
    rcases dir with rfl|⟨ne,_⟩
    · simp [anchor]
    exact (ne one).elim
  have e (x : ℂ) : move (anchor L b) (fun y => g (y+offset q p)) x =
      move (anchor L b) g (x+offset q p) := by
    rw [move,move,add_right_comm x]
  simp only [e]
  change η ≤ ∫ x, move (anchor L b) g (shifted q p x) ∂q.paths
  linarith only [large,h,fine]

end CutOverlaps.History.Sets.Scan

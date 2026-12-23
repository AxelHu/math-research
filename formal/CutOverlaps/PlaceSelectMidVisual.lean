import CutOverlaps.PlaceSelectMidPredict

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [Fintype X]
    [MeasurableSpace Y]
    [MeasurableSpace Γ]
    [MeasurableSpace U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ
namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

variable {P : Cells (Path q.R)}
    {σ : Probe.Sampling q.paths P γ (ν.prod (q.seedLaw p)) α}
    {O : Cells (Path q.R)} (g : Lens.Gate φ I σ.screen.label N T C)

theorem seen
    (actual : g.word = f.door) (joint : σ.sample = f.joint p)
    (read : O.refines (symbol f.gate)) (loc : O.refines (q.location p v))
    (cost : ∀ z, ∀ a ∈ I, ∀ b ∈ I, dist a b ≤ (2:ℝ)^o *
      dist (run (f.front z) a) (run (f.front z) b)) (w : Path q.R) :
    Lens.Reports σ O (((symbol (a.tag u ∘ f.target)).pair (symbol f.shown)).atPoint w)
      f.truePick (g.forecast f.seed ∘ Locate.join a.word (f.short (f.shown (w 0))))
      (Locate.error v o) := by
  intro x hx y hy same
  have first : f.shown (x 0) = f.shown (w 0) := hx.2
  have second : f.shown (y 0) = f.shown (w 0) := hy.2
  simp only [joint]
  refine ⟨read x same,?_⟩
  rw [←first]
  simp only [Function.comp_apply,Lens.Gate.forecast,actual]
  exact f.visible p (first.trans second.symm) (loc _ same) (cost _)

omit [Fintype A]

theorem known : Indexing (symbol f.target) f.truePick := fun _ _ same => same

theorem base_read : (symbol f.target).refines (symbol (a.tag u ∘ f.target)) :=
  fun _ _ same => congrArg (a.tag u) (show f.target _ = f.target _ from same)

theorem decides : Probe.Determines (symbol (a.tag u ∘ f.target))
    (symbol (a.tag w ∘ f.target)) f.truePick :=
  fun _ _ _ same => congrArg (a.tag w) same

theorem resolved (live : 1 ≤ M) {x y : Path q.R}
    (near : ∀ z ∈ I, dist (run (a.word (f.truePick x)) z)
       (run (a.word (f.truePick y)) z) ≤ period (w+M*n+1)) :
    y ∈ (symbol (a.tag w ∘ f.target)).atPoint x := by
  change a.tag w (f.truePick y) = a.tag w (f.truePick x)
  by_contra ne
  obtain ⟨z,hz,far⟩ := a.apart live (Ne.symm ne)
  exact far.not_ge ((near z hz).trans (by linarith only [period_pos (w+M*n+1)]))

end Cut
end Mid

end CutOverlaps.History.Sets

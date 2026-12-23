import CutOverlaps.PlaceSelectMidTiming

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Mid
open Shield Cells Decision DistinctPressure DistinctPressure.PacketGain

variable {M B N T v u w j e o J : ℕ} {C α θ ε : ℝ} {q : Pack A}
    {X Y Γ U : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {κ : Measure X} {ρ : Measure Y} {γ : Measure Γ} {ν : Measure U}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ
namespace Cut
variable (f : Cut q a κ ρ γ ν) (p : Normal F K D I V i r)

variable [Nonempty X] {R S E L G H V₀ : ℕ} {label : Cells Γ}
    (d : Disks.Ground F K D I V i r) {c : Locate.Atlas I V}
    (a₀ : Lens.Precision D ε θ)

theorem test (live : 1 ≤ M)
    (time : Timing d c a₀ C M S E L G V₀ n)
    (short : ∀ z, a.length+(f.short z).length ≤ E*n)
    (early : cost d E L G ≤ H)
    (small : ∀ z, Locate.attr φ (f.short z) ≤ period (V₀*n+(roof J+1)*n))
    (power : Locate.Power ρ (fun z => run (f.short z) 0) (V₀*n)
      (period ((3*M+roof J+1)*n)))
    (front : ∀ z, (f.front z).length ≤ S*n)
    (high : 2*d.data.maximum ≤ C)
    (size : ∀ z, Shield.cost φ (f.door z) 0 ≤ ↑(G*(L*n):ℕ))
    (near : ∀ z z', z' ∈ label.atPoint z → ∀ y ∈ I,
      dist (run (f.door z) y) (run (f.door z') y) ≤ period (L*n))
    (lists : Lens.Lists (ν.prod (q.seedLaw d.base)) f.seed (L*n) θ a₀.β)
    (rich : ∀ y ∈ K, (D-a₀.η)*(L*n:ℕ) ≤ Cells.entropy γ univ
      (Lens.polar D (L*n) (fun z => deriv (run (f.door z)) y)) label)
    (O : Cells (Path q.R)) (showing : O.refines (symbol f.shown)) (read : O.refines (symbol f.gate))
    (j : ℕ) (hj : j < J) :
    let x := Defect.resolution n j
    (1-ε)*Cells.entropy q.paths univ (symbol (a.tag (depth (x/8)) ∘ f.target))
      (symbol (a.tag (H*n) ∘ f.target)) ≤
      cmi q.paths (symbol f.target) (O.pair (q.gate d.base (x/2)))
        (symbol (a.tag (H*n) ∘ f.target)) + 6 := by
  intro x
  have price (z : Y) : d.P*(f.front z).length + n ≤ (d.P*S+1)*n := by
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (front _)) le_rfl
  let gate := Lens.make d f.door high size near
  obtain ⟨l⟩ := lists
  refine f.window d live time.budget (Locate.single time.big j) (height hj)
    short (Mid.early d early) small power (fun z => inverse d (price z) time.bound)
    a₀ high gate rfl (time.count _ Fintype.card_pos (cap a)) l ?_
    ((fst _ _).trans showing) ((fst _ _).trans read) (snd _ _)
  exact fun y => rich (f.seed y) (d.base.core.stable _ y.2.property)

end Cut
end Mid

end CutOverlaps.History.Sets

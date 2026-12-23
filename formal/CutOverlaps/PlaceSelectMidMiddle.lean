import CutOverlaps.PlaceSelectMidPower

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
    {κ : Measure X} (ρ : Measure Y) (γ : Measure Γ) (ν : Measure U)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {a : Target φ I M n X} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {r : ℂ} [Fintype A]

local notation "run" => RealMultipliers.word φ

variable [Nonempty X] [Nonempty Y] [Nonempty Γ] [Nonempty U]
    (P A₀ : Y → List A) (G : Γ → List A) (S : U → List A)
    (D₀ : List A)

variable {W : Plan φ I M} (Q : Slotted W.S) (a : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "B₀" => box ρ γ ν P A₀ G S D₀
local notation "T₀" => Box.draw a Q B₀ κ m

variable {L E H O G₀ R V₀ : ℕ} {label : Cells Γ} {Z : Type*} (old : Word Q.q.R m → Z)
    (d : Disks.Ground F K D I V i r) {c : Locate.Atlas I V}
    (a₀ : Lens.Precision D (ε/10) θ) {error : ℝ}

local notation "X₀" => Box.target (m := m) a Q B₀ κ
local notation "N₀" => Box.outside (m := m) a Q B₀ κ
local notation "W₀" => Box.copies (m := m) a Q B₀ κ
local notation "R₀" => symbol (a.tag (H*n) ∘ X₀)
local notation "ℒ" => PacketGain.base R₀ (symbol (id ∘ N₀)) (symbol (old ∘ W₀))

theorem middle (live : 1 ≤ M) (pos : 0 ≤ ε)
    (time : Timing d c a₀ (2*d.data.maximum) M O E L G₀ V₀ n)
    (short : ∀ z, a.length+(A₀ z).length ≤ E*n)
    (early : cost d E L G₀ ≤ H)
    (small : ∀ z, Locate.attr φ (A₀ z) ≤ period (V₀*n+(roof J+1)*n))
    (power : Locate.Power ρ (fun z => run (A₀ z) 0) (V₀*n)
      (period ((3*M+roof J+1)*n)))
    (front : ∀ z, (P z).length ≤ O*n)
    (size : ∀ z, Shield.cost φ (G z) 0 ≤ ↑(G₀*(L*n):ℕ))
    (near : ∀ z z', z' ∈ label.atPoint z → ∀ y ∈ I,
      dist (run (G z) y) (run (G z') y) ≤ period (L*n))
    (uniform : Split.Uniform d T₀ n L B R θ a₀.β)
    (last : ∀ z (w : Word Q.q.R m), (S z ++ (Q.q.row w ++ D₀)).length ≤ R*n)
    (rich : ∀ y ∈ K, (D-a₀.η)*(L*n:ℕ) ≤ Cells.entropy γ univ
      (Lens.polar D (L*n) (fun z => deriv (run (G z)) y)) label)
    (error_le : 6 ≤ error) (j : ℕ) (hj : j < J) :
    let h := Defect.resolution n j
    (1-ε)*Cells.entropy (T₀).paths univ (symbol (a.tag (depth (h/8)) ∘ X₀)) R₀ ≤
      cmi (T₀).paths (symbol X₀) ((ℒ).pair ((T₀).gate d.base (h/2))) R₀ + error := by
  intro h
  let f := experiment ρ γ ν P A₀ G S D₀ Q a κ m
  have showY : (ℒ).refines (symbol f.shown) := by
    intro x y h
    have e : N₀ (y 0) = N₀ (x 0) := h.2.1
    exact congrArg Prod.fst e
  have showG : (ℒ).refines (symbol f.gate) := by
    intro x y h
    have e : N₀ (y 0) = N₀ (x 0) := h.2.1
    exact congrArg (fun z => z.2.1) e
  have lists := uniform.shifted (ν.prod (Q.q.roll m)) f.last (fun z => last z.1 z.2)
    (L*n) le_rfl
  have gain := f.test d a₀ live time short early small power front le_rfl size
    near lists rich ℒ showY showG j hj
  exact (mul_le_mul_of_nonneg_right (by linarith only [pos] : 1-ε ≤ 1-ε/10)
    (Cells.entropy_nonneg _ MeasurableSet.univ _ _)).trans
      (gain.trans (add_le_add le_rfl error_le))

end Mid

end CutOverlaps.History.Sets

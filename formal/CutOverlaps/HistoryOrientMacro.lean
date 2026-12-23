import CutOverlaps.HistoryOrientInner

/-! The deterministic number of whole packets is at most 10 M N/b.
All costs are at most 20 M N, where M is fixed by the gain theorem. -/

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

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

open MobiusOverlaps.Cuts (Word)
open Macro (seam depth width)

variable {H U : ℕ}

theorem Cut.supply [NeZero J] (s : Cut q L T J) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (h : Good d J δ n c c q.ν q.word) (hn : 0 < n) (hc : c ≤ n)
    (rate : 12*c*δ ≤ ε*n) (start : 4*δ ≤ ε*H) (one : 1 ≤ H) (pm : 0 < M)
    (gain : ∀ N, H*n ≤ N → Gain φ K I D L T δ η ε M J N) :
    q.Macro φ I K D n H (10*M) (20*M) η := by
  intro N hN
  have big := (Nat.le_mul_of_pos_left n one).trans hN
  have budget : 4*n*δ ≤ ε*N := by
    have step := mul_le_mul_of_nonneg_right start (Nat.cast_nonneg n)
    have cap := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) err
    rw [Nat.cast_mul] at cap
    linarith only [step,cap]
  have pay := Macro.profile_budget pos err big hc rate budget J
  let p := Macro.depth n N
  have hp : 0 < p := Nat.succ_pos _
  have wide : 0 < Macro.width p := by unfold Macro.width;omega
  obtain ⟨label,thin,rich⟩ := s.derivative pos h p hp (Macro.deep hn N) pay (gain N hN)
  refine ⟨M*Macro.width p,Macro.length_budget hn big M,label,?_,thin,rich⟩
  intro w
  rw [Nat.cast_mul (20*M)]
  exact (row_price q h _ (Nat.mul_pos pm wide) pos w).trans (Macro.price_budget big hc M)


end CutOverlaps.History.Oriented

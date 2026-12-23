import CutOverlaps.PlaceSelectSpliceStage

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Defect

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {M L J t : ℕ} {c θ ζ C τ : ℝ} (W : Plan φ I M)

local notation "dim" => ENNReal.toReal (dimH K)
local notation "surplus" => pressure K F dim


def Supply (c : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ (Q : Slotted W.S) (J : ℕ), 0 < J →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1/20 →
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
      ∃ n ≥ N, ∃ z : Stage p W Q L n J c θ ζ C, z.error ≤ τ*n

theorem contradiction (live : 1 ≤ M) (nonneg : 0 ≤ c) (all : Supply p W c) : False := by
  have g : 0 < surplus := p.gap.2.2
  have log : 0 ≤ Pressure.bits M := div_nonneg
    (Real.log_nonneg (by exact_mod_cast live)) Pressure.log_two_pos.le
  obtain ⟨θ,eps,small,budget⟩ := small_budget (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    nonneg) log g
  obtain ⟨s,b,ζ,margin⟩ := Scale.exists_margins eps
  obtain ⟨J,large,windows⟩ := window_count (M := Pressure.bits M) eps
  obtain ⟨Q,best⟩ := Slotted.optimum p W.S
    (show 0 < surplus / (2*(W.b+1:ℝ)) by positivity)
  have hz := margin.2.2.2.2
  obtain ⟨L,C,nn,build⟩ := all θ eps small Q J large ζ hz.1 hz.2.1
  have tol : 0 < surplus / 72 := by positivity
  obtain ⟨N,after⟩ := eventually_atTop.1 (((ready p W L hz.1 hz.2.1).and
    (remainder_small nn tol)).and (eventually_ge_atTop Q.slots))
  obtain ⟨n,hn,z,fee⟩ := build _ tol N
  obtain ⟨⟨ok,err⟩,full⟩ := after n hn
  obtain ⟨T,drop⟩ := z.decrease live full nonneg eps small nn margin ok windows budget
    (by linarith only [fee,err])
  exact (best T).not_ge drop

end Shield

end CutOverlaps.History.Sets

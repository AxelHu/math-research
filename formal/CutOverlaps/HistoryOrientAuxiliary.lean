import CutOverlaps.HistoryOrientTwo
import CutOverlaps.HistoryScanExpense
import CutOverlaps.PlaneGainTransport
import CutOverlaps.PlaneGainTurns
import CutOverlaps.PlaceSelectLensCard

/-! The auxiliary imaginary coordinate of a bounded sum costs at
most N plus a fixed number of bits, even conditionally. -/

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

theorem scalar_cost (f : E → ℝ) (R : Cells E) (N : ℕ)
    (nn : 0 ≤ C) (bound : ∀ e, |f e| ≤ C) :
    entropy μ univ (scalar N f) R ≤ N - bits (2*C+4) := by
  let P := scalar N f
  let k := P.parts.card+1
  have pos : 0 < k := Nat.succ_pos _
  have list : Lists P R k := by
    intro x
    exact ⟨P.parts,Nat.le_succ _,fun y _ => P.finite.mem_toFinset.mpr (mem_range_self y)⟩
  have a := list.price μ pos MeasurableSet.univ
  rw [probReal_univ,one_mul] at a
  have upper : k * period N ≤ 2*C+4 := by
    have h : (P.parts.card : ℝ) * period N ≤ 2*C+3 := Lens.scalar_budget f nn bound
    unfold k
    push_cast
    linarith only [h,Jet.unit N]
  have pk : (0:ℝ) < k := Nat.cast_pos.mpr pos
  have h := Scan.anti (mul_pos pk (period_pos N)) upper
  refine a.trans (le_sub_comm.mp ?_)
  have he : bits (k * period N) = N - bits (1/k) := by
    rw [← Scan.scale_bits N,bits,bits,bits,Real.log_mul pk.ne' (period_pos _).ne',
      one_div,Real.log_inv]
    ring
  exact h.trans_eq he

theorem log_modulus (z w : ℂ) (small : |radial z-radial w| ≤ period N) :
    |(Complex.log z).re - (Complex.log w).re| ≤ period N := by
  have one : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have e (a : ℂ) : (Complex.log a).re = radial a * Real.log 2 := by
    rw [Complex.log_re,radial,div_mul_cancel₀ _ log_two_pos.ne']
  rw [e,e,←sub_mul,abs_mul,abs_of_pos log_two_pos]
  exact (mul_le_of_le_one_right (abs_nonneg _) one).trans small

end CutOverlaps.History.Oriented

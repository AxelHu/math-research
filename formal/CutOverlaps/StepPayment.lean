import CutOverlaps.StepSignal
import CutOverlaps.GroupGainPrefixTotal

/-! The entropy gain paid for a detected crossing. Summing at
deterministic depths only uses ordinary prefix conditioning. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step
open Line TestGeometry GroupGain GroupGain.Prefix Phase Continuations

variable {A Y 𝕜 : Type*} [RCLike 𝕜] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜} {q : Scalar f Z} {p : Process A}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → ℤ}
    {a h η κ : ℝ} {z : 𝕜} {b l D L m : ℕ} {U : Finset ℕ}

def Margins.gain (M : Margins a h η D) := min (η*M.α/8) 1

theorem Margins.gain_pos (M : Margins a h η D) (pos : 0 < η) : 0 < M.gain :=
  lt_min (div_pos (mul_pos pos M.pos) (by norm_num)) zero_lt_one

theorem payment (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z) (hp : p.Positive)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Margins a h η D)
    {v₀ v₁ : Word A l} (pair : PairBound q a h M.ξ v₀ v₁) (hκ : 0 < κ)
    (W : Word A b) (room : m+l ≤ b)
    (slow : ∀ w : Path A, Drop (scale f Z w) D)
    (us : U ⊆ Finset.range (L+1))
    (detect : ∀ u ∈ U, M.K ≤ L-u ∧ η ≤ contrast μ x (2^(L-u)))
    (j : ℕ) (hj : j < m) (w : Path A)
    (earned : 0 < weight p l κ f Z M.β U j w) :
    reward κ M.gain * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      profit (μ.prod p.law) (O x (shiftValue (b := b) q L W z))
        (R A Y (j+1+l)) (univ ×ˢ cylinder 0 (block 0 (j+1) w)) := by
  obtain ⟨good,u,mem,high,low⟩ := weight_pos earned
  have crossed := low.le.trans (slow w j)
  rw [← size_block f Z (j+1) w] at high crossed
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp (us mem))
  obtain ⟨hk,read⟩ := detect u mem
  obtain ⟨probe,hpr,clear⟩ := distinguish inv hz pa ph pos M pair W
    (block 0 (j+1) w) (b := b) (by omega) crossed high hu hk read
  exact child_profit p μ x _ hp hκ (M.gain_pos pos) (min_le_right _ _)
    _ good v₀ v₁ probe hpr (fun v hv w hw =>
      (min_le_left _ _).trans (clear v hv w hw))

end CutOverlaps.Step

import CutOverlaps.StepPlaneSignal
import CutOverlaps.StepCredit

/-! Charge the information of a detected crossing. The finite
projection used for the entropy calculation is chosen for the entire
experiment before revealing any prefix. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step.Plane
open GroupGain GroupGain.Prefix TestGeometry Phase Continuations

variable {A Y : Type*} [Nonempty A] {f : A → ℂ → ℂ} {Z : Set ℂ} {q : Planar f Z}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → GridPoint}
    {a h η κ ε : ℝ} {z : ℂ} {b l D L m n u : ℕ} {U : Finset ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] {p : Process A}

def Settings.gain (M : Settings a h η D) := min M.γ 1

theorem Settings.gain_pos (M : Settings a h η D) : 0 < M.gain :=
  lt_min M.pos zero_lt_one

theorem payment (inv : ∀ i, MapsTo (f i) Z Z) (hz : z ∈ Z) (hp : p.Positive)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Settings a h η D)
    {v₀ v₁ v₂ : Word A l} (pair : PlaneBound q a h (M.γ/8) v₀ v₁ v₂) (hκ : 0 < κ)
    (W : Word A b) (room : m+l ≤ b)
    (slow : ∀ w : Path A, Drop (scale f Z w) D)
    (us : U ⊆ Finset.range (L+1))
    (detect : ∀ u ∈ U, M.K ≤ L-u ∧ η ≤ contrast μ x (2^(L-u)))
    (e : PlaneGain.Code)
    (fits : InjOn e (range (fun t : Y × Word A b => x t.1 + observation q L W z t.2)))
    (j : ℕ) (hj : j < m) (w : Path A)
    (earned : 0 < weight p l κ f Z M.β U j w) :
    reward κ M.gain * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      profit (μ.prod p.law) (O (e ∘ x) (e ∘ observation (b := b) q L W z))
        (R A Y (j+1+l)) (univ ×ˢ cylinder 0 (block 0 (j+1) w)) := by
  obtain ⟨good,i,mem,high,low⟩ := weight_pos earned
  have crossed := low.le.trans (slow w j)
  rw [← size_block f Z (j+1) w] at high crossed
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp (us mem))
  obtain ⟨hk,read⟩ := detect i mem
  obtain ⟨r,probe,hpr,clear⟩ := distinguish inv hz pa ph pos M pair W
    (block 0 (j+1) w) (b := b) (by omega) crossed high hu hk read
  obtain ⟨g,range,eq⟩ := decode (μ := μ) (x := x) (s := observation (b := b) q L W z)
    fits hpr
  refine child_profit p μ (e ∘ x) (e ∘ observation (b := b) q L W z) hp hκ M.gain_pos
    (min_le_right _ _) _ good v₀ r g range ?_
  intro v hv y hy
  simp only [Function.comp_apply,eq]
  exact (min_le_left _ _).trans (clear v hv y hy)

end CutOverlaps.Step.Plane

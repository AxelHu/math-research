import CutOverlaps.ClockPacketLabels
import CutOverlaps.ClockPacketDensity

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K₀ : Set unitInterval} (q : Source K₀)

/-- The observed cells can vary from one product to another.
Only the uniform perturbation size is prescribed. -/
def Responds (P Q : ℝ → ℝ) (j : ℕ) (e γ : ℝ) : Prop :=
  ∃ (h : ℤ → ℝ) (R : ℝ → ℝ), (∀ i, h i ∈ Icc 0 1) ∧
    Integrable (fun x => R (q.output x)) q.paths ∧
    γ ≤ (∫ x, R (q.output x) ∂q.paths) ∧
    ∀ x ∈ Line.segment, ∀ y z : ℝ, |y-P x| ≤ e → |z-Q x| ≤ e →
      R x ≤ h (digit j 0 z) - h (digit j 0 y)

theorem Responds.flip {P Q : ℝ → ℝ} {j : ℕ} {e γ : ℝ} (h : Responds q P Q j e γ) :
    Responds q Q P j e γ := by
  obtain ⟨f,R,unit,it,gap,read⟩ := h
  refine ⟨fun i => 1-f i,R,?_,it,gap,?_⟩
  · intro i
    exact ⟨sub_nonneg.mpr (unit i).2,sub_le_self _ (unit i).1⟩
  intro x hx y z hy hz
  rw [sub_sub_sub_cancel_left]
  exact read x hx z y hz hy

variable {K a u r d M η α : ℝ} {g F V : ℝ → ℝ}

def error (K u : ℝ) := 2 * (bill K * u)
def credit (K M η α : ℝ) := (α*η/2) / (2*ceiling K M)

theorem credit_pos (bk : 1 ≤ K) (pm : 0 < M) (pη : 0 < η) (pα : 0 < α) :
    0 < credit K M η α :=
  div_pos (by positivity) (mul_pos (by norm_num) (ceiling_pos bk pm))

def signed (d r K M u : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (|d| * delta r g x - error K u) / (2*ceiling K M)

theorem signed_mean (t : Test r g) (kp : 1 ≤ K) (pm : 0 < M) (pη : 0 < η)
    (good : η ≤ ∫ x, delta r g (q.output x) ∂q.paths)
    (hd : α ≤ |d|) (cost : error K u ≤ α*η/2) :
    Integrable (fun x => signed d r K M u g (q.output x)) q.paths ∧
    credit K M η α ≤ ∫ x, signed d r K M u g (q.output x) ∂q.paths := by
  have it := (t.integrable q).const_mul |d|
  refine ⟨(it.sub (integrable_const _)).div_const _,?_⟩
  unfold credit signed
  rw [integral_div,integral_sub it (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (ceiling_pos kp pm).le)
  linarith only [cost,mul_le_mul hd good pη.le (abs_nonneg _)]

end DistinctPressure.PacketGain.Clock

import CutOverlaps.HistoryScanEffect

/-! Accuracy after inserting the actual clock. Taylor is
used only for the map, never for the bounded test. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

def difference (φ : A → ℂ → ℂ) (O Q : List A) (z : ℂ) :=
  RealMultipliers.word φ Q z - RealMultipliers.word φ O z

structure Gap (φ : A → ℂ → ℂ) (I : Set ℂ) (O Q : List A) (α B E : ℝ) : Prop where
  low : α*E ≤ ‖difference φ O Q 0‖
  high : ‖difference φ O Q 0‖ ≤ B*E
  rate : ∀ x ∈ I, ‖difference φ O Q x - difference φ O Q 0‖ ≤ B*E*‖x‖

def noise (g : Ground F K D I V i r) (B s t : ℝ) :=
  B * (s*g.C) + g.data.loss*(s*g.C)*B + g.data.loss*t*g.data.maximum*B

variable (gap : Gap φ I O Q α B E)
include g gap

theorem Gap.comparison (p : ℕ) (B₀ : List A) (hx : x ∈ I) :
    ‖W (clock Q i p B₀) x - W (clock O i p B₀) x - difference φ O Q 0‖ ≤
      B*E*(‖r‖^p * g.C) := by
  rw [clock_at g _ _ _ (g.base.base hx),clock_at g _ _ _ (g.base.base hx)]
  exact (gap.rate _ (argument_in g B₀ p hx)).trans
    (mul_le_mul_of_nonneg_left (argument_bound g B₀ p hx)
      ((norm_nonneg _).trans gap.high))

theorem Gap.displacement (p : ℕ) (B₀ : List A) (hx : x ∈ I)
    (mem : x + step φ O B₀ r p (difference φ O Q 0) x ∈ I)
    (short : ‖step φ O B₀ r p (difference φ O Q 0) x‖ ≤ t) :
    dist (W (clock Q i p B₀) x)
      (W (clock O i p B₀) (x + step φ O B₀ r p (difference φ O Q 0) x)) ≤
      noise g B (‖r‖^p) t * E := by
  let d := difference φ O Q 0
  let w := step φ O B₀ r p d x
  let f := W (clock O i p B₀)
  let y := W (clock Q i p B₀) x
  have h := g.quadratic (clock O i p B₀) (g.base.sys.sub hx) (g.base.sys.sub mem)
  rw [dist_eq_norm,add_sub_cancel_left] at h
  have a := h.trans (show g.data.loss * ‖w‖ ^ 2 * ‖deriv f x‖ ≤
      g.data.loss * t * (g.data.maximum*(B*E)) from by
    have positive := (norm_nonneg w).trans short
    have up := (effect_norm g O B₀ p d hx).2.trans
      (mul_le_mul_of_nonneg_left gap.high (zero_le_one.trans g.data.large))
    have c := mul_le_mul_of_nonneg_left short g.data.loss_nn
    change ‖deriv f x‖*‖w‖ ≤ _ at up
    have v := mul_le_mul c up (by positivity) (mul_nonneg g.data.loss_nn positive)
    linarith only [v])
  have b := (effect_error g O B₀ p d hx).trans (mul_le_mul_of_nonneg_left gap.high
    (mul_nonneg g.data.loss_nn (mul_nonneg (by positivity) (zero_le_one.trans g.one))))
  have c := gap.comparison g p B₀ hx
  have eq : y - f (x+w) = (y-f x-d) - (deriv f x*w-d) -
      (f (x+w)-f x-w*deriv f x) := by ring
  change dist y (f (x+w)) ≤ _
  rw [dist_eq_norm,eq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  unfold noise
  change ‖f (x+w) - f x - w*deriv f x‖ ≤ _ at a
  change ‖deriv f x*w-d‖ ≤ _ at b
  change ‖y-f x-d‖ ≤ _ at c
  linarith only [a,b,c]

end Frame

end CutOverlaps.History.Sets.Scan

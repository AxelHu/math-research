import CutOverlaps.HistoryDiskInverse

/-! Relative cancellation of the right exterior word and
control of the derivative of the inverse transition. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p

local notation "W" => RealMultipliers.word φ
variable {δ : ℝ} {x y γ : ℂ}

theorem pull (b : List A) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (nn : 0 ≤ ε)
    (near : dist (W b x) (W b z) ≤ ε*‖deriv (W b) y‖) :
    dist x z ≤ p.data.maximum^2*ε := by
  have pm := zero_lt_one.trans_le p.data.large
  have big := (p.derivatives b hz hy).upper
  apply le_of_mul_le_mul_left _ (p.large b hz)
  refine (p.lipschitz b hz hx).2.trans ?_
  calc
    _ ≤ p.data.maximum*(ε*(p.data.maximum*‖deriv (W b) z‖)) :=
      mul_le_mul_of_nonneg_left (near.trans (mul_le_mul_of_nonneg_left big nn)) pm.le
    _ = _ := by ring

def drift (p : Ground F K D I V i q) :=
  p.data.maximum*(5+p.data.loss*(2*p.data.maximum^2))

theorem drift_nn : 0 ≤ p.drift := by
  have pm := zero_lt_one.trans_le p.data.large
  have nn := p.data.loss_nn
  unfold drift
  positivity

theorem derivative_transition {a b : List A} {T : ℂ → ℂ}
    (pd : 0 ≤ δ) (hy : y ∈ V) (hx : x ∈ ball 0 r) (reg : Bound T 0 r p.C)
    (map : MapsTo T (ball 0 r) V) (eq : EqOn ((W b) ∘ T) (W a) (ball 0 r))
    (gap : dist (T x) y ≤ 2*p.data.maximum^2*δ)
    (close : ‖deriv (W a) x - deriv (W b) y‖ ≤ 5*δ*‖deriv (W b) y‖) :
    ‖deriv T x-1‖ ≤ p.drift*δ := by
  have near := isOpen_ball.mem_nhds hx
  have dt := reg.smooth.differentiableAt near
  have db := (F.hol b _ (p.base.inside (map hx))).differentiableAt
  have same : (W b) ∘ T =ᶠ[𝓝 x] W a := eq.eventuallyEq_of_mem near
  have chain := same.deriv_eq
  rw [deriv_comp x db dt] at chain
  have est := p.derivatives b hy (map hx)
  have pm := zero_lt_one.trans_le p.data.large
  have nn := p.data.loss_nn
  apply le_of_mul_le_mul_left _ (p.large b (map hx))
  rw [←norm_mul,mul_sub,chain,mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv (W b) y) _).trans ?_
  rw [norm_sub_rev (deriv (W b) y)]
  have bigger := est.lower
  calc
    _ ≤ (5*δ)*‖deriv (W b) y‖ + p.data.loss*dist (T x) y*‖deriv (W b) y‖ :=
      add_le_add close est.error
    _ ≤ (5*δ)*(p.data.maximum*‖deriv (W b) (T x)‖) +
        p.data.loss*(2*p.data.maximum^2*δ)*(p.data.maximum*‖deriv (W b) (T x)‖) := by gcongr
    _ = _ := by unfold drift; ring


end Ground

end CutOverlaps.History.Disks

import CutOverlaps.HistoryDiskLink

/-! Paying the relative derivative error and the rescaling
factor. The exponent depends only on the inner length and the
desired accuracy, not on the exterior row bound. -/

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

variable {d L s b m J E U : ℕ} {ρ : ℝ} {κ : ℕ → ℕ}

theorem choose_tag (hr : p.Room r) (pr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ 5*δ ≤ 1 ∧ δ < r/2 ∧ p.rate r*δ ≤ ρ := by
  have tend := Ball.periods_zero.const_mul (p.rate r)
  have t' := Ball.periods_zero.const_mul 5
  rw [mul_zero] at tend t'
  obtain ⟨k,a,c,e⟩ := ((t'.eventually (gt_mem_nhds one_pos)).and
    ((Ball.periods_zero.eventually (gt_mem_nhds (half_pos hr.pos))).and
      (tend.eventually (gt_mem_nhds pr)))).exists
  exact ⟨period k,period_pos _,a.le,c,e.le⟩

theorem derivative_fee (b U : ℕ) (pd : 0 < δ) :
    ∃ T : ℕ, U < T ∧ ∀ᶠ m : ℕ in atTop, ∀ k ≤ b*m,
      2*period (T*m)/p.h ≤ δ*‖q^k‖ := by
  obtain ⟨P,_,lower⟩ := Jet.power_slope p.base.pos
  let T := U+P*b+1
  refine ⟨T,by unfold T;omega,?_⟩
  filter_upwards [Jet.absorb (show P*b < T by unfold T;omega) (2/p.h/δ)] with m pay
  intro k hk
  have low : period (P*b*m) ≤ ‖q^k‖ := by
    rw [norm_pow,Nat.mul_assoc]
    exact (Jet.anti (Nat.mul_le_mul_left _ hk)).trans (lower k)
  rw [mul_comm δ,←div_le_iff₀ pd]
  exact le_trans (by ring_nf;exact le_rfl : 2*period (T*m)/p.h/δ ≤ 2/p.h/δ*period (T*m))
    (pay.trans low)

omit p in
theorem scalar_decay (k : ℕ → ℝ) (t : Tendsto k atTop (𝓝 0)) (C : ℝ) (pd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, C*k m < δ := by
  have e := t.const_mul C
  rw [mul_zero] at e
  exact e.eventually (gt_mem_nhds pd)

theorem shrink (growth : ∃ v : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ v*κ m) :
    Tendsto (fun m => ‖q^(κ m)‖) atTop (𝓝 0) := by
  simp only [norm_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one p.base.pos.le p.base.small).comp
    (Cylinder.grows growth)


end Ground

end CutOverlaps.History.Disks

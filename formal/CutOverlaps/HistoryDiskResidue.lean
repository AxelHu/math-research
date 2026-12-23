import CutOverlaps.HistoryDiskPayment

/-! Precision after the inverse of a fixed marker and after
Taylor truncation, with constants absorbed into the two extra
dyadic exponents. -/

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

def total (p : Ground F K D I V i q) (L : ℕ) (r : ℝ) (γ : ℂ) (ε : ℝ) :=
  polyLoss L r p.C*‖γ‖^L + 2*p.data.maximum^2*ε

theorem residue (hr : p.Room r) (J : ℕ)
    (speed : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^L ≤ period ((U+1)*m))
    {T : ℕ} (big : U < T) :
    ∀ᶠ m : ℕ in atTop,
      p.total L r (q^(κ m)) (period (T*m)) < p.reach J ∧
      p.fee J*p.total L r (q^(κ m)) (period (T*m)) ≤ period (U*m) := by
  let B := polyLoss L r p.C + 2*p.data.maximum^2
  have pr := hr.pos
  have pc := zero_lt_one.trans_le p.one
  have nn : 0 ≤ polyLoss L r p.C := by unfold polyLoss;positivity
  obtain ⟨pos,cost⟩ := p.available J
  filter_upwards [speed,scalar_decay _ (Jet.decay (U+1) (Nat.succ_pos U)) B pos,
    Jet.absorb (Nat.lt_succ_self U) (p.fee J*B)] with m quick fit small
  have cap : p.total L r (q^(κ m)) (period (T*m)) ≤ B*period ((U+1)*m) := by
    unfold total B
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left quick nn)
      (mul_le_mul_of_nonneg_left (Jet.anti (Nat.mul_le_mul_right m big)) (by positivity))
  rw [mul_assoc] at small
  exact ⟨cap.trans_lt fit,(mul_le_mul_of_nonneg_left cap cost.le).trans small⟩

theorem tail (r : ℝ) (L : ℕ)
    (speed : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^d ≤ period ((E+1)*m)) :
    ∀ᶠ m : ℕ in atTop, weight L r p.C*‖q^(κ m)‖^d ≤ period (E*m) := by
  have nn : 0 ≤ weight L r p.C :=
    mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _) (zero_le_one.trans p.one)
  filter_upwards [speed,Jet.absorb (Nat.lt_succ_self E) (weight L r p.C)] with m a b
  exact (mul_le_mul_of_nonneg_left a nn).trans b


end Ground

end CutOverlaps.History.Disks

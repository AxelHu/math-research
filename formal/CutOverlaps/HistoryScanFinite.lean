import CutOverlaps.HistoryScanDiscount
import CutOverlaps.ClockPacketLength

/-! Finite predictive and recovery estimates for every
admissible clock packet. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable [Fintype A] (p : Normal F K D I V i r)
    {J s : ℕ} {T : Set (Path q.R)}
    (cap₀ : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)

open Clock (Reserve entryFee unitFee)
variable {C E P U N : ℕ} {τ θ ρ : ℝ}

open Clock (layer_pick totalDepth step_limit step_room finishing)
variable {M P₀ : ℕ}
include cap₀

theorem finite (l : ℕ) (pl : 0 < l)
    (widths : Wide q φ P n ρ) (typ : Typical q φ I l (l*width q φ) n θ)
    (balanced : Balanced q p M (width q φ) l (θ*l*n))
    (size : ∀ i, n ≤ (q.word i).length) (loc : ∀ i, z i ∈ I)
    (acc : Accurate φ I z B (t*n) (totalDepth P C*l*n))
    (focus : Focus q φ I z B e β m H)
    (pay : Reserve (reserveIndex P₀) C a b (2*d) m H t β θ τ ((l:ℝ)*n) (Dictionary.price q.ν id))
    (small₁ : θ ≤ 1) (base : (J:ℝ)+5 ≤ θ*n)
    (ca : P ≤ P₀) (cm : M*P ≤ P₀) (ch : totalDepth P C ≤ P₀)
    (deep : ((totalDepth P C:ℝ)+1) ≤ M*ρ)
    (fine : B*period a ≤ e) (pb : 0 < B) (kn : b+a ≤ n)
    (small : B * period n ≤ 1)
    (wide : H ≤ l*n) (tl : t ≤ l) :
    Efficient q p l (C*l*n) (l*width q φ) (τ*l*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' tl
  have cap : (k+t)*width q φ ≤ P*(k+t)*n := by
    rw [Nat.mul_comm P,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ widths.2
  have time : M*((k+t)*width q φ) ≤ P₀*(k+t)*n := by
    apply (Nat.mul_le_mul_left M cap).trans
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cm)
  obtain ⟨E,de,ed⟩ := layer_pick C n (k+t) _ pl pay.width kn
  have h : (k+t)*width q φ + (k+t)*width q φ + H + E*(b+a) ≤ totalDepth P C*(k+t)*n := by
    have g := step_limit widths.2 (show k+t ≤ k+t by omega) ed
    omega
  have e := step_room deep widths.1 (show k+t ≤ k+t by omega)
  exact typ.discount p cap₀ pl balanced
    size loc acc focus pay small₁ base
    (cap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ca))) time
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ch)) h (by omega) pb fine ed
    (finishing pl de pb small)


end CutOverlaps.History.Sets.Scan

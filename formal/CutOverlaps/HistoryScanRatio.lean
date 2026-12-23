import CutOverlaps.HistoryScanCoordinates

/-! The displacement is frozen at the zero of the clock.
Only the innermost derivative varies along the support.
Both it and its reciprocal have the same relative estimate. -/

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

def column (φ : A → ℂ → ℂ) (B₀ : List A) (τ x : ℂ) :=
  τ / deriv (RealMultipliers.word φ B₀) x

def dual (φ : A → ℂ → ℂ) (B₀ : List A) (τ a x : ℂ) :=
  deriv (RealMultipliers.word φ B₀) x * a / τ

include g

theorem paired (hτ : τ ≠ 0) (B₀ : List A) (a : ℂ) (hx : x ∈ I) :
    dual φ B₀ τ a x * column φ B₀ τ x = a := by
  have h := norm_pos_iff.mp (g.large B₀ (g.base.sys.sub hx))
  unfold dual column
  field_simp

theorem norm_column (hx : x ∈ I) (τ : ℂ) (B₀ : List A) :
    ‖column φ B₀ τ x‖ * ‖deriv (W B₀) x‖ = ‖τ‖ := by
  rw [column,norm_div,div_mul_cancel₀ _ (g.large B₀ (g.base.sys.sub hx)).ne']

theorem relative (hx : x ∈ I) (hy : y ∈ I) (τ : ℂ) (B₀ : List A) :
    dist (column φ B₀ τ x) (column φ B₀ τ y) ≤
      g.data.loss * dist x y * ‖column φ B₀ τ x‖ := by
  have h := g.large B₀ (g.base.sys.sub hx)
  have j := g.large B₀ (g.base.sys.sub hy)
  have e : (column φ B₀ τ x - column φ B₀ τ y) * deriv (W B₀) y =
      (deriv (W B₀) y - deriv (W B₀) x)*column φ B₀ τ x := by
    unfold column
    field_simp [norm_pos_iff.mp h,norm_pos_iff.mp j]
  have d := (g.derivatives B₀ (g.base.sys.sub hy) (g.base.sys.sub hx)).error
  apply le_of_mul_le_mul_right _ j
  rw [dist_eq_norm,←norm_mul,e,norm_mul,norm_sub_rev]
  linarith only [mul_le_mul_of_nonneg_right d (norm_nonneg (column φ B₀ τ x))]

theorem relative_dual (hx : x ∈ I) (hy : y ∈ I) (τ a : ℂ) (B₀ : List A) :
    dist (dual φ B₀ τ a x) (dual φ B₀ τ a y) ≤
      g.data.loss * dist x y * ‖dual φ B₀ τ a y‖ := by
  have d := (g.derivatives B₀ (g.base.sys.sub hy) (g.base.sys.sub hx)).error
  rw [dist_eq_norm,dual,dual,←sub_div,←sub_mul,norm_div,norm_mul,norm_div,norm_mul,
    ←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right d (norm_nonneg _)) (norm_nonneg _)

theorem column_bound (hx : x ∈ I)
    (h : g.data.maximum*‖τ‖ ≤ t*‖deriv (W B₀) 0‖) :
    ‖column φ B₀ τ x‖ ≤ t := by
  apply le_of_mul_le_mul_right _ (g.large B₀ g.center)
  have d := (g.derivatives B₀ g.center (g.base.sys.sub hx)).lower
  refine (mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans ?_
  rw [mul_left_comm,norm_column g hx]
  exact h

theorem dual_bound (hx : x ∈ I) (hτ : τ ≠ 0)
    (h : g.data.maximum*‖a‖*‖deriv (W B₀) 0‖ ≤ t*‖τ‖) :
    ‖dual φ B₀ τ a x‖ ≤ t := by
  rw [dual,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr hτ)]
  have d := (g.derivatives B₀ g.center (g.base.sys.sub hx)).upper
  linarith only [h,mul_le_mul_of_nonneg_right d (norm_nonneg a)]

end Frame

end CutOverlaps.History.Sets.Scan

import CutOverlaps.HistoryScanTransfer

/-! A finite family of possible row lengths yields a split
with little excess. No limiting entropy profile is assumed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

def Balanced (B w l : ℕ) (e : ℝ) : Prop :=
  pointPrice q p (l*w+B*(l*w)) ≤ pointPrice q p (l*w) + pointPrice q p (B*(l*w)) + e

include p in
theorem width_bound : ∃ C : ℕ, ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^C := by
  obtain ⟨R,b⟩ := isBounded_iff_forall_norm_le.mp p.compact.isBounded
  obtain ⟨C,big⟩ := pow_unbounded_of_one_lt (R+R) (by norm_num : (1:ℝ)<2)
  refine ⟨C,fun x y hx hy => ?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add (b _ hx) (b _ hy)).trans big.le)

theorem balanced_row {B a m : ℕ} (pB : 1 ≤ B) (pm : 0 < m)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ J : ℕ, ∀ (q : Pack A) (n w : ℕ), 0 < n → w ≤ a*n →
      ∃ l : ℕ, m ≤ l ∧ l ≤ J ∧ Balanced q p B w l (ε*l*n) := by
  obtain ⟨C,cap⟩ := width_bound p
  obtain ⟨J,choose⟩ := Clock.scale_choice (C := ((C:ℝ)+a+2)*2) pB pe pm
  refine ⟨J,fun q n w pn size => ?_⟩
  have bound (j : ℕ) (hj : m ≤ j) :
      pointPrice q p (j*w) ≤ ((C:ℝ)+a+2)*2*j*n := by
    refine (upper q p C cap _).trans ?_
    have le : (1:ℝ) ≤ (j:ℝ)*n := by
      exact_mod_cast (show 1 ≤ j*n from Nat.mul_pos (pm.trans_le hj) pn)
    have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left j size)
    push_cast at h ⊢
    linarith only [h,le,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) C)]
  obtain ⟨l,low,high,eq⟩ := choose (fun j => pointPrice q p (j*w)) n (by positivity)
    (fun _ => point_nonneg _ _ _) bound
  rw [show (B+1)*l*w = l*w+B*(l*w) by ring,Nat.mul_assoc B l w] at eq
  exact ⟨l,low,high,eq⟩


end CutOverlaps.History.Sets.Scan

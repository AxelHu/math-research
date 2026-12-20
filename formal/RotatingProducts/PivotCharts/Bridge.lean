import RotatingProducts.PivotCharts.Profile
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Transfer exterior witnesses from the actual matrices to the
diagonal factorizations constructed by elimination. -/

noncomputable section

namespace PivotCharts

open RotatingProducts Matrix

variable {K : Type*} [NormedField K] {n : ℕ} {C D H : ℝ}
  {f g : ℕ → ℝ} {X Y : Chart K n}

/-- Evaluate one exterior vector on the rows of the actual inverse.
The scale u may be any nonzero coefficient in the original basis. -/
def Test (A : Square K n) (f : ℕ → ℝ) (C : ℝ) (k : Fin n)
    (v : Exterior K n k.val) (u : K) : Prop :=
  ∀ J, ‖coeff v A⁻¹ J‖ * f (k.val + 1) ≤ C * ‖u‖

def Shared (A B : Square K n) (f g : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ k : Fin n, k.val + 2 ≤ n → Cut f C k.val →
    ∃ (v : Exterior K n k.val) (I : Row n (k.val+1)), coeff v 1 I ≠ 0 ∧
      Test A f C k v (coeff v 1 I) ∧ Test B g C k v (coeff v 1 I)

theorem Test.transfer {k : Fin n} {v : Exterior K n k.val} {u : K}
    (h : Test X.matrix f C k v u) (a : Related n H X.mass f) (hh : 0 ≤ H)
    (hd : H * C ≤ D) : X.RelativeTest D k v u := by
  have he : X.matrix⁻¹ = X.inverse := inv_eq_left_inv X.inverse_matrix
  intro J
  have hJ := h J
  rw [he] at hJ
  calc
    _ ≤ ‖coeff v X.inverse J‖ * (H * f (k.val+1)) :=
      mul_le_mul_of_nonneg_left (a _ k.isLt).1 (norm_nonneg _)
    _ = H * (‖coeff v X.inverse J‖ * f (k.val+1)) := mul_left_comm _ _ _
    _ ≤ H * (C * ‖u‖) := mul_le_mul_of_nonneg_left hJ hh
    _ ≤ D * ‖u‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

theorem Shared.transfer (h : Shared X.matrix Y.matrix f g C)
    (a : Related n H X.mass f) (b : Related n H Y.mass g)
    (hc : 0 ≤ C) (hh : 0 < H) (hd : C * H ^ 4 ≤ D) (ht : H * C ≤ D) :
    RelativeOutputs X Y D := by
  intro k hk hg
  obtain ⟨j,hj⟩ := hk
  have hi : k.val + 2 ≤ n := by omega
  have hf (l) (hl : l ≤ n) : 0 ≤ f l := by
    apply nonneg_of_mul_nonneg_right _ hh
    exact (X.mass_pos l).le.trans (a l hl).1
  have cut := (mass_cut_of_gap k hi hg).transfer hi (fun l _ => (X.mass_pos l).le)
    hf hc hh a hd
  obtain ⟨v, I, hv, h₁, h₂⟩ := h k hi cut
  exact ⟨v, I, hv, h₁.transfer a hh.le ht, h₂.transfer b hh.le ht⟩

theorem compare_charts (a : Related n H X.mass f) (b : Related n H Y.mass g)
    (c : Related n C f g) (hc : 0 ≤ C) (hh : 0 ≤ H) (hd : H * C * H ≤ D) :
    Comparable X Y D :=
  ((a.trans c hh hc).trans b.symm (mul_nonneg hh hc) hh).raise
    (fun l _ => ⟨(X.mass_pos l).le, (Y.mass_pos l).le⟩) hd

theorem bounded_raise (h : X.Bounded C) (hd : C ≤ D) : X.Bounded D :=
  ⟨fun i j => (h.P i j).trans hd, fun i j => (h.P' i j).trans hd,
   fun i j => (h.Q i j).trans hd, fun i j => (h.Q' i j).trans hd⟩

end PivotCharts

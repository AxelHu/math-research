import CutOverlaps.CompactActions

/-! Exponential distortion for a common left factor, from
single-letter estimates. The parameter D is measured in bits. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A M : Type*} [Monoid M] [MetricSpace M] {f : A → M} {D : ℕ}

def InverseBound (f : A → M) (D : ℕ) : Prop :=
  ∀ a u v, dist u v ≤ (2:ℝ)^D * dist (f a * u) (f a * v)

theorem InverseBound.product (h : InverseBound f D)
    (n : ℕ) (x : Path A) (u v : M) :
    dist u v ≤ (2:ℝ)^(D*n) * dist (multiply f n x * u) (multiply f n x * v) := by
  induction n generalizing u v with
  | zero => simp [multiply]
  | succ n ih =>
    refine (h (x n) u v).trans ?_
    have step := mul_le_mul_of_nonneg_left (ih (f (x n) * u) (f (x n) * v))
      (by positivity : (0:ℝ) ≤ 2^D)
    simpa only [multiply,Nat.mul_succ,add_comm (D*n),pow_add,mul_assoc] using step

theorem InverseBound.remove (h : InverseBound f D) {m : ℕ} {x y : Path A}
    (same : multiply f m x = multiply f m y) (n : ℕ) :
    dist (part f m n x) (part f m n y) ≤
      (2:ℝ)^(D*m) * dist (multiply f (m+n) x) (multiply f (m+n) y) := by
  rw [multiply_add,multiply_add f m n y,←same]
  exact h.product m x _ _

variable {X : Type*} [MetricSpace X] [CompactSpace X] {g : A → Action X}

theorem action_lower (lower : ∀ a x y,
    dist x y ≤ (2:ℝ)^D * dist ((g a).map x) ((g a).map y)) : InverseBound g D :=
  fun a => Action.cancel (by positivity) (lower a)

theorem action_bound {C : ℝ} (lower : ∀ a x y,
    dist x y ≤ C * dist ((g a).map x) ((g a).map y)) :
    ∃ D : ℕ, InverseBound g D := by
  obtain ⟨D,hD⟩ := exists_nat_gt C
  have e : (D:ℝ) ≤ 2^D := by exact_mod_cast D.lt_two_pow_self.le
  refine ⟨D,action_lower (fun a x y => (lower a x y).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (hD.le.trans e) dist_nonneg

end CutOverlaps.Components

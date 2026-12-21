import CutOverlaps.DifferenceCut

/-! Once the remainder is at most half of the true distance,
the largest sampled contrast controls that distance. The same
divided differences control the normalized Lipschitz bound. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J : Set ℂ} [CompactSpace I]
    {r : RegularSystem g I J}
    {x y : Path A} {n : ℕ} {a : I} {C B D E F b : ℝ}

def gap (r : RegularSystem g I J) (n : ℕ) (x y : Path A) :=
  dist (multiply r.inner n y) (multiply r.inner n x)

structure Located (r : RegularSystem g I J) (n : ℕ) (x y : Path A) (a : I) (B : ℝ) : Prop where
  height : gap r n x y ≤ B*‖difference g n x y a‖
  variation : ∀ u v : I, dist (difference g n x y u) (difference g n x y v) ≤
    B*dist u v*gap r n x y

theorem height_bound (le : 2*C ≤ B)
    (hit : gap r n x y ≤ C*(‖difference g n x y a‖+F))
    (residual : 2*C*F ≤ gap r n x y) :
    gap r n x y ≤ B*‖difference g n x y a‖ := by
  linarith only [hit,residual,mul_le_mul_of_nonneg_right le
    (norm_nonneg (difference g n x y a))]

theorem located {f : ℂ → ℂ} {V : I → ℂ} (pb : 0 < b) (pc : 0 < C)
    (le : 2*C ≤ B) (large : (C+1)*D ≤ B)
    (eq : ∀ u : I, difference g n x y u = f (V u))
    (bound : ∀ u v, dist (V u) (V v) ≤ D*b*dist u v)
    (h : Control V f b (C*(‖difference g n x y a‖+F)))
    (residual : 2*C*F ≤ gap r n x y) : Located r n x y a B := by
  have nn : 0 ≤ gap r n x y := dist_nonneg
  have upper := (r.close n y x h.amount).mpr (by
    intro z hz
    rw [dist_eq_norm]
    change ‖difference g n x y (⟨z,hz⟩ : I)‖ ≤ _
    rw [eq]
    exact h.height _)
  refine ⟨height_bound le upper residual,?_⟩
  have size : C*(‖difference g n x y a‖+F) ≤ (C+1)*gap r n x y := by
    have e : ‖difference g n x y a‖ ≤ gap r n x y := read r n x y a
    linarith only [mul_le_mul_of_nonneg_left e pc.le,residual,nn]
  intro u v
  rw [eq u,eq v]
  apply le_of_mul_le_mul_left _ pb
  refine (h.variation u v).trans ((mul_le_mul size (bound u v) dist_nonneg
    (mul_nonneg (by positivity) nn)).trans ?_)
  have charge := mul_le_mul_of_nonneg_right large
    (mul_nonneg (mul_nonneg pb.le (dist_nonneg (x := u) (y := v))) nn)
  linarith only [charge]

end CutOverlaps.Interpolate

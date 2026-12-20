import VariationTests.Blocks
import VariationTests.Price

/-! Conditional centering on a suffix, orthogonality at unequal times,
and the pointwise decomposition of a word sum. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {Ω D Y E : Type*} [Fintype Ω] [Fintype D] [Fintype Y]
  [DecidableEq Y] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Ω → ℝ}

def guess (w : Ω → ℝ) (y : Ω → Y) (d : Ω → D) (u : D → ℝ)
    (v : Y → D → E) (s : Y) : E :=
  blend (onFiber w y d u s) (v s)

def noise (w : Ω → ℝ) (y : Ω → Y) (d : Ω → D) (u : D → ℝ)
    (v : Y → D → E) (x : Ω) : E :=
  v (y x) (d x) - guess w y d u v (y x)

theorem zero_inner (hw : ∀ x, 0 ≤ w x)
    (y : Ω → Y) (d : Ω → D) (u : D → ℝ) (v : Y → D → E) (G : Y → E) :
    ∑ x, w x * ⟪noise w y d u v x, G (y x)⟫_ℝ = 0 := by
  simp only [noise, inner_sub_left, guess, blend, sum_inner, real_inner_smul_left,
    mul_sub, sum_sub_distrib]
  have h := disintegrate hw y d u (fun s a => ⟪v s a, G s⟫_ℝ)
  exact sub_eq_zero.mpr h

theorem project_energy (hw : ∀ x, 0 ≤ w x)
    (y : Ω → Y) (d : Ω → D) (u : D → ℝ) (v : Y → D → E) :
    (∑ x, w x * ‖noise w y d u v x‖ ^ 2) ≤
      ∑ x, w x * ‖v (y x) (d x)‖ ^ 2 := by
  let G := guess w y d u v
  let M := noise w y d u v
  have h := zero_inner hw y d u v G
  have decomp (x : Ω) :
      w x * ‖v (y x) (d x)‖ ^ 2 =
      w x * ‖M x‖ ^ 2 + 2 * (w x * ⟪M x, G (y x)⟫_ℝ) + w x * ‖G (y x)‖ ^ 2 := by
    have hx : M x + G (y x) = v (y x) (d x) := sub_add_cancel _ _
    conv_lhs => rw [← hx, norm_add_sq_real]
    ring
  rw [sum_congr rfl (fun x _ => decomp x), sum_add_distrib, sum_add_distrib,
    ← mul_sum]
  change (∑ x, w x * ⟪M x, G (y x)⟫_ℝ) = 0 at h
  rw [h, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))

omit [Fintype Ω] [Fintype Y] [Fintype D] [DecidableEq D] [DecidableEq Y]
    [InnerProductSpace ℝ E] in
lemma factor_map (y : Ω → Y) (G : Ω → E)
    (h : ∀ x z, y x = y z → G x = G z) :
    ∃ F : Y → E, ∀ x, F (y x) = G x := by
  classical
  let F : Y → E := fun s =>
    if hs : ∃ x, y x = s then G hs.choose else 0
  refine ⟨F, fun x => ?_⟩
  have he : ∃ z, y z = y x := ⟨x, rfl⟩
  simpa only [F, dif_pos he] using h he.choose x he.choose_spec

variable {n : ℕ} {Yt : ℕ → Ω → Y} {digit : ℕ → Ω → D}

def residual (w : Ω → ℝ) (y : ℕ → Ω → Y) (d : ℕ → Ω → D)
    (u : D → ℝ) (v : ℕ → Y → D → E) (i : ℕ) :=
  noise w (y (i+1)) (d i) u (v i)

theorem Refines.noise_pair (h : Refines n Yt digit) (hw : ∀ x, 0 ≤ w x)
    (u : D → ℝ) (v : ℕ → Y → D → E) {i j : ℕ} (hij : i < j) (hj : j < n) :
    ∑ x, w x * ⟪residual w Yt digit u v i x, residual w Yt digit u v j x⟫_ℝ = 0 := by
  have same : ∀ x z, Yt (i+1) x = Yt (i+1) z →
      residual w Yt digit u v j x = residual w Yt digit u v j z := by
    intro x z hx
    obtain ⟨h1, h2⟩ := (h j hj x z).mp (h.later hij hj.le hx)
    simp only [residual, noise, h1, h2]
  obtain ⟨F,hF⟩ := factor_map _ _ same
  have hzero := zero_inner hw (Yt (i+1)) (digit i) u (v i) F
  simp_rw [hF] at hzero
  exact hzero

end VariationTests

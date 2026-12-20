import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Weighted positive power sums and their strict Jensen inequality.
The assignment cost uses unit weights, the mixture uses its given weights.
-/

noncomputable section
namespace FiniteHeightGrids

variable {I : Type*} [Fintype I] {p a b : ℝ} {w x y : I → ℝ}

def moment (p : ℝ) (w x : I → ℝ) := ∑ i, w i * x i ^ p

def mix (a b : ℝ) (x y : I → ℝ) : I → ℝ := fun i => a*x i+b*y i

def root (p : ℝ) (w x : I → ℝ) := (moment p w x) ^ p⁻¹

theorem moment_pos (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (hx' : ∃ i, 0 < x i) (p : ℝ) : 0 < moment p w x := by
  obtain ⟨i,hi⟩ := hx'
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (Real.rpow_nonneg (hx j) _))
    ⟨i,Finset.mem_univ i,mul_pos (hw i) (Real.rpow_pos_of_pos hi _)⟩

theorem root_pos (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (hx' : ∃ i, 0 < x i) (p : ℝ) : 0 < root p w x :=
  Real.rpow_pos_of_pos (moment_pos hw hx hx' p) _

theorem mix_expansion (a b p : ℝ) (w x y : I → ℝ) :
    a * moment p w x + b * moment p w y =
      ∑ i, w i * (a*x i^p+b*y i^p) := by
  simp only [moment,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem mix_term (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (i : I) :
    w i * (mix a b x y i)^p ≤ w i * (a*x i^p+b*y i^p) := by
  refine mul_le_mul_of_nonneg_left ?_ (hw i).le
  simpa only [mix,smul_eq_mul] using
    (convexOn_rpow hp.le).2 (show x i ∈ Set.Ici (0:ℝ) from hx i)
      (show y i ∈ Set.Ici (0:ℝ) from hy i) ha.le hb.le hab

theorem moment_mix (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    moment p w (mix a b x y) ≤ a * moment p w x + b * moment p w y := by
  rw [mix_expansion]
  exact Finset.sum_le_sum fun i _ => mix_term hp hw hx hy ha hb hab i

theorem moment_mix_strict (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hne : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    moment p w (mix a b x y) < a * moment p w x + b * moment p w y := by
  rw [mix_expansion]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext hne)
  refine Finset.sum_lt_sum (fun j _ => mix_term hp hw hx hy ha hb hab j)
    ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left ?_ (hw i)⟩
  simpa only [mix,smul_eq_mul] using
    (strictConvexOn_rpow hp).2 (show x i ∈ Set.Ici (0:ℝ) from hx i)
      (show y i ∈ Set.Ici (0:ℝ) from hy i) hi ha hb hab

end FiniteHeightGrids

import EntropyIncrements.Variance.Factor

/-!
# Passing between full labels and products of cut coordinates

Here the function being tested is arbitrary. In particular it may be a
score from the finite model, or a fixed test of the output law.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

theorem Law.cut_copies {α : Type*} (P : Law α) (S : Exhaustion α)
    (n : ℕ) (f : α × α → ℝ) :
    P.copies.cut S.copies n f =
      P.cut S n (fun a => P.cut S n (fun b => f (a,b))) := by
  have h : P.copies.mass S.copies n = P.mass S n * P.mass S n := by
    simp only [Law.mass,Law.copies,Exhaustion.copies,sum_product,mul_sum,mul_comm]
  rw [Law.cut,h,Law.cut]
  simp only [Law.cut, Law.copies, Exhaustion.copies, sum_product, ← mul_div_assoc,
    ← sum_div, div_div, mul_sum, mul_assoc]

namespace Factor
universe u v
variable {G : Type v} (F : Factor.{u} G)

abbrev alphabet (n : ℕ) (i : Bool) := ↥(F.cuts i n)
abbrev row (n : ℕ) := ∀ i, F.alphabet n i
abbrev v (n : ℕ) (i : Bool) := cutWeight (F.w i) (F.cuts i n)
abbrev wn (n : ℕ) := cutLaw F.w F.cuts n

def liftRow (n : ℕ) (a : F.row n) : F.Label := fun i => (a i).1

theorem v_pos (n : ℕ) (i : Bool) : ∀ a, 0 < F.v n i a := cutWeight_pos (F.pos i) _

theorem v_sum (n : ℕ) (i : Bool) : ∑ x, F.v n i x = 1 :=
  cutWeight_sum (F.pos i) ((F.stage i).present n)

theorem wn_pos (n : ℕ) : ∀ a, 0 < F.wn n a := weight_pos (F.v_pos n)

theorem wn_sum (n : ℕ) : ∑ x, F.wn n x = 1 := weight_sum (F.v_sum n)

theorem cut_eq (n : ℕ) (f : F.Label → ℝ) :
    F.law.cut F.rectangles n f = ∑ a, F.wn n a * f (F.liftRow n a) := by
  unfold Law.cut
  rw [← sum_coe_sort (F.rectangles.cells n),sum_div]
  change (∑ a : ↥(box F.cuts n), weight F.w a.1 * f a.1 / (∑ b ∈ box F.cuts n, weight F.w b)) = _
  rw [← (boxEquiv F.cuts n).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← div_mul_eq_mul_div,box_cutWeight]
  rfl

theorem swap_lift (n : ℕ) (a b : F.row n) :
    F.swap (F.liftRow n a,F.liftRow n b) = F.liftRow n (kept.piecewise a b) := by
  funext i
  by_cases h : i ∈ kept <;> simp [swap, liftRow, piecewise, h]

theorem projection_square (n : ℕ) (f : F.Label → ℝ) :
    F.law.copies.cut F.rectangles.copies n (Law.cross F.swap f) =
      ∑ a, F.wn n a * (proj (F.v n) kept (f ∘ F.liftRow n) a) ^ 2 := by
  let g := f ∘ F.liftRow n
  rw [Law.cut_copies, F.cut_eq]
  have h := proj_test (F.v_sum n) kept g (proj (F.v n) kept g)
    (proj_depends (F.v n) kept g)
  simp only [sq,mul_assoc] at h ⊢
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun a _ => ?_
  rw [F.cut_eq]
  simp only [Law.cross,F.swap_lift,g,Function.comp_apply,proj,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

theorem cut_projected_eq (n : ℕ) (f : F.Label → ℝ) :
    F.law.finiteProjected F.swap F.rectangles n f =
      ∑ a, F.wn n a * (proj (F.v n) kept (f ∘ F.liftRow n) a -
        ∑ b, F.wn n b * f (F.liftRow n b)) ^ 2 := by
  have h := proj_sq_diff (F.v_sum n) (empty_subset kept) (f ∘ F.liftRow n)
  rw [Law.finiteProjected,F.projection_square,F.cut_eq]
  simp only [proj_empty,← sum_mul,weight_sum (F.v_sum n),one_mul,Function.comp_apply] at h
  exact h.symm

end Factor

end EntropyIncrements.Gauss.Factors

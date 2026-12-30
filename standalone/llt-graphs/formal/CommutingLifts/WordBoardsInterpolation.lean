module
public import CommutingLifts.WordBoardsSamples
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Interpolation on the full binary height board over any field with two distinct roots
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WordBoards

open Finset
open scoped Classical

open MvPolynomial GraphicCuts GraphicCuts.Shift

variable {I J K : Type*} [Field K]

theorem interpolate [Fintype J] (z : I → J → K)
    (sep : ∀ a b : J, a ≠ b → ∃ i, z i a ≠ z i b) :
    Function.Surjective (MvPolynomial.eval₂Hom (algebraMap K (J → K)) z) := by
  let f := MvPolynomial.eval₂Hom (algebraMap K (J → K)) z
  have pair (a b : J) : ∃ p, f p a = 1 ∧ (a ≠ b → f p b = 0) := by
    by_cases e : a = b
    · exact ⟨1,by simp,fun h => (h e).elim⟩
    obtain ⟨i,hi⟩ := sep a b e
    refine ⟨C (z i a - z i b)⁻¹ * (X i - C (z i b)),?_,?_⟩
    · simp only [f, map_mul, eval₂Hom_C, map_sub, eval₂Hom_X', Pi.mul_apply, Pi.sub_apply]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · intro _
      simp only [f, map_mul, eval₂Hom_C, map_sub, eval₂Hom_X', Pi.mul_apply, Pi.sub_apply]
      change (z i a - z i b)⁻¹ * (z i b - z i b) = 0
      simp
  choose p hp hq using pair
  intro w
  refine ⟨∑ a, C (w a) * ∏ b, p a b, ?_⟩
  funext a
  change f (∑ a, C (w a) * ∏ b, p a b) a = w a
  rw [map_sum, Finset.sum_apply, sum_eq_single_of_mem a (mem_univ a)]
  · rw [map_mul, map_prod, Pi.mul_apply, Finset.prod_apply, prod_eq_one (fun b _ => hp a b), mul_one]
    exact congrFun (eval₂Hom_C _ _ _) a
  · intro b _ he
    rw [map_mul, map_prod, Pi.mul_apply, Finset.prod_apply,
      show (∏ c, f (p b c) a) = 0 from prod_eq_zero (f := fun c => f (p b c) a)
        (mem_univ a) (hq b a he), mul_zero]

variable {n : ℕ} {t : Parents n} {d : Bounds (Labels n)} {u v : K}

theorem on_board (e : u ≠ v) (hd : Tight d) (hl : linked n t d)
    (hc : center d (potential n t)) :
    LinearIndependent K (good n (table u v n t d) (width d)) := by
  let _ := Fintype.ofFinite (Index n (width d))
  let _ := Fintype.ofEquiv (Index n (width d)) (heightIndex n t d hd hc).symm
  have sep (x y : Board n d) (hne : x ≠ y) : ∃ i, table u v n t d i x ≠ table u v n t d i y := by
    by_contra! h
    exact hne (Subtype.ext (distinguish e n t x.val y.val (steps n t d _ hl x.property)
      (steps n t d _ hl y.property) (funext h)))
  have hs : Sym (width d) := fun i j => by simp [width,add_comm]
  have a := span_eq_top (monic_quad u v) (degree_quad u v) n t _ _ hs
    (samples u v n t d hd hl hc) (interpolate _ sep)
  apply linearIndependent_of_top_le_span_of_card_eq_finrank a.ge
  rw [Module.finrank_pi]
  exact Fintype.card_congr (heightIndex n t d hd hc).symm

end WordBoards

end
end CommutingLifts

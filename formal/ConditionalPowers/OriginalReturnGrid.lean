import ConditionalPowers.OriginalReturnChain
import ConditionalPowers.GridJump

/-! Actual clipped quotient grids. Two operator bounds suffice for all
invariant quotients with the same constants. No separation of images or
pointwise probability bounds enter the geometric ambiguity. -/

noncomputable section
open Set Real MeasureTheory
namespace ConditionalPowers.OriginalReturnInformation
open OriginalSourceFamilies OriginalReturnClass OriginalReturnWeights
open EntropyObservations EntropyFromLabels EntropyLower BlockGridGeometry GridJump

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type} [Fintype J]

structure QuotientBounds (V : Submodule ℝ E) (Q : E →L[ℝ] (J → ℝ)) (U D : ℝ) : Prop where
  norm : ‖Q‖ ≤ U
  nonneg : 0 ≤ D
  vanishes : ∀ v ∈ V, Q v = 0
  lifts : ∀ x, ∃ v ∈ V, ‖x-v‖ ≤ D * ‖Q x‖

variable {V : Submodule ℝ E} {Q : E →L[ℝ] (J → ℝ)} {U D : ℝ}

theorem project {x y : E} {r : ℝ}
    (h : QuotientBounds V Q U D) (e : Tube V x y r) :
    ‖Q x - Q y‖ ≤ U*r := by
  obtain ⟨v,hv,he⟩ := e
  have l := Q.le_opNorm (x-y-v)
  rw [map_sub,map_sub,h.vanishes v hv,sub_zero] at l
  exact l.trans (mul_le_mul h.norm he (norm_nonneg _) ((norm_nonneg Q).trans h.norm))

def grid (Q : E →L[ℝ] (J → ℝ)) (R t : ℝ) (x : E) :=
  observe (cap R t) (exp t • Q x)

theorem grid_lift (h : QuotientBounds V Q U D) {R t : ℝ} {x y : E}
    (hx : ‖Q x‖ ≤ R) (hy : ‖Q y‖ ≤ R) (eq : grid Q R t x = grid Q R t y) :
    Tube V x y (2*D * exp (-t)) := by
  have ex := corner_close (cap R t) (exp t • Q x) (coord hx t)
  have ey := corner_close (cap R t) (exp t • Q y) (coord hy t)
  unfold grid at eq
  rw [eq] at ex
  have hxy : ‖exp t • Q x - exp t • Q y‖ ≤ 2 := by
    rw [←sub_sub_sub_cancel_right (exp t • Q x) (exp t • Q y)
      (corner (observe (cap R t) (exp t • Q y)))]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,←map_sub] at hxy
  obtain ⟨v,hv,e⟩ := h.lifts (x-y)
  refine ⟨v,hv,e.trans ?_⟩
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left hxy h.nonneg]

theorem budget {m : ℕ} (h : QuotientBounds V Q U D) (x : Fin m → E)
    (C R t : ℝ) [DecidableEq J] :
    Ambiguity V x C t (2*D) (grid Q R t ∘ x)
      ((2*⌈U*(2*C+2*D)⌉₊+1)^Fintype.card J) := by
  let N := ⌈U*(2*C+2*D)⌉₊
  intro b
  refine ⟨window (cap R t) (exp t • Q (x b)) N,window_card _ _ _,?_⟩
  intro a e
  apply observe_mem_window
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (project h e) (exp_pos _).le).trans ?_
  have eq : exp t * (U*((2*C+2*D)*exp (-t))) = U*(2*C+2*D) := by
    rw [exp_neg]; field_simp
  rw [eq]
  exact Nat.le_ceil _

end ConditionalPowers.OriginalReturnInformation

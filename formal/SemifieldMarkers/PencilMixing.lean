import SemifieldMarkers.DirectionBounds
import SemifieldMarkers.TraceCharacter

namespace SemifieldMarkers.PencilMixing

open Finset MvPolynomial SemifieldMarkers.TraceCharacter SemifieldMarkers.FourierMixing
open scoped BigOperators Classical

variable {f k : Type*} [Field f] [Field k] [Fintype f] [Fintype k] [Algebra f k]

abbrev Directions (r : ℕ) (k : Type*) [Zero k] := {x : Fin r → k // x≠0}

noncomputable def filterTrace {t r n m : ℕ} (tr : k →ₗ[f] f)
    (P : Fin t → MvPolynomial (Fin (n+1)) k)
    (A : Directions r k → Matrix (Fin (n+1)) (Fin m) k)
    (b : Directions r k → (Fin (n+1) → k))
    (y : Fin m → k) (x : Directions r k) : Fin t → f :=
  fun i => tr (eval (b x+(A x).mulVec y) (P i))

theorem nontrivial_character_bounds {t r n m d : ℕ}
    (hr : 0 < r) (hm : 0 < m) (hq : d < Fintype.card k)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ d → (i:k) ≠ 0)
    (tr : k →ₗ[f] f) (htr : Function.Surjective tr)
    (P : Fin t → MvPolynomial (Fin (n+1)) k) (hP : ∀ i, (P i).totalDegree ≤ d)
    (A : (Fin r → k) → Matrix (Fin (n+1)) (Fin m) k)
    (b : (Fin r → k) → (Fin (n+1) → k))
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin r) k))
    (B : (Fin m → k) → Fin (n+1) → MvPolynomial (Fin r) k)
    (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hB : ∀ y i, (B y i).totalDegree ≤ 1)
    (hD : ∀ x, x≠0 → eval x M.det≠0)
    (hPencil : ∀ x, x≠0 → ∀ y,
      ((eval x).mapMatrix M).mulVec (b x+(A x).mulVec y) = fun i => eval x (B y i))
    (hMotion : ∀ a : Fin t → f, a ≠ 0 → ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (b x₁+(A x₁).mulVec y) (polyCombination a P)-eval (b x₁) (polyCombination a P) ≠
      eval (b x₂+(A x₂).mulVec y) (polyCombination a P)-eval (b x₂) (polyCombination a P))
    (χ : AddChar (Fin t → f) ℂ) (hχ : χ ≠ 0) :
    let T := filterTrace tr P (fun x : Directions r k => A x.val) (fun x : Directions r k => b x.val)
    ∃ bad : Directions r k → Finset (Directions r k),
      (∀ j, (bad j).card ≤ d*(n+1)*Fintype.card k^(r-1)) ∧
      (∀ i j, i ∉ bad j →
        ‖corr T χ i j‖ ≤ (Fintype.card (Fin m → k) : ℝ)*
          (2*(Fintype.card k : ℝ)^(-min (1/2:ℝ) (1/(2:ℝ)^(d-1))))) := by
  classical
  dsimp only
  let H := Directions r k
  obtain ⟨a,ψ,ha,hψ,hcharEq⟩ := trace_filter_character χ hχ tr htr P
  let Q := polyCombination a P
  let g (x : Fin r → k) (y : Fin m → k) := b x+(A x).mulVec y
  let bad (j : H) := (univ : Finset H).filter
    (fun i => ∃ c : k, ∀ y : Fin m → k, eval (g i.val y) Q-eval (g j.val y) Q=c)
  have hQ := polyCombination_degree a P hP
  have hv : ∃ y x₁ x₂, x₁≠0 ∧ x₂≠0 ∧
      eval (g x₁ y) Q-eval (g x₁ 0) Q ≠ eval (g x₂ y) Q-eval (g x₂ 0) Q := by
    simpa only [g,Q,Matrix.mulVec_zero,add_zero] using hMotion a ha
  refine ⟨bad,?_,?_⟩
  · intro j
    exact SquareMovement.affine_bad_partners hr Q d hQ M B g hM hB hD hPencil hv j
  · intro i j hij
    have hn : ¬∃ c : k, ∀ y : Fin m → k, eval (g i.val y) Q-eval (g j.val y) Q=c :=
      fun h => hij (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hEq (y : Fin m → k) :
        χ (filterTrace tr P (fun x : H => A x.val) (fun x : H => b x.val) y i -
          filterTrace tr P (fun x : H => A x.val) (fun x : H => b x.val) y j) =
          ψ (eval (g i.val y) Q-eval (g j.val y) Q) := by
      rw [χ.map_sub_eq_div,ψ.map_sub_eq_div]
      change χ (fun ℓ => tr (eval (g i.val y) (P ℓ))) /
               χ (fun ℓ => tr (eval (g j.val y) (P ℓ))) = _
      rw [hcharEq,hcharEq]
    have hSum : corr (filterTrace tr P (fun x : H => A x.val) (fun x : H => b x.val))
        χ i j = ∑ y : Fin m → k, ψ (eval (g i.val y) Q-eval (g j.val y) Q) :=
      Finset.sum_congr rfl (fun y _ => hEq y)
    change ‖corr (filterTrace tr P (fun x : H => A x.val) (fun x : H => b x.val)) χ i j‖ ≤ _
    rw [hSum]
    exact polynomial_pair_correlation hm Q hQ hq hchar ψ hψ (A i.val) (A j.val)
      (b i.val) (b j.val) hn

end SemifieldMarkers.PencilMixing

import CutOverlaps.PairSwap
import Mathlib.Algebra.BigOperators.Fin

/-! The exchange gives two distinct words of the same weight for
every product choice of letters, including zero weights. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Line.SwapPair

variable {A M : Type*} [Nonempty A] {f : A → ℝ → ℝ} (q : SwapPair f)

theorem word_ne : q.word false ≠ q.word true := by
  intro eq
  have e := congrFun eq (Fin.natAdd q.a (Fin.castAdd (1 + q.b) (0 : Fin 1)))
  apply q.ne
  simpa only [word,swapWord,Fin.append_right,Fin.append_left,Bool.false_eq_true,
    ↓reduceIte] using e

theorem word_injective : Function.Injective q.word := by
  intro u v same
  cases u <;> cases v
  · rfl
  · exact (q.word_ne same).elim
  · exact (q.word_ne same.symm).elim
  rfl

variable [CommMonoid M]

omit [Nonempty A] in
theorem append_prod {a b : ℕ} (g : A → M) (u : Word A a) (v : Word A b) :
    (∏ i, g (Fin.append u v i)) = (∏ i, g (u i)) * ∏ i, g (v i) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem word_prod (g : A → M) :
    (∏ i, g (q.word false i)) = ∏ i, g (q.word true i) := by
  simp only [word,swapWord,append_prod,Bool.false_eq_true,↓reduceIte,Fin.prod_univ_one]
  rw [mul_left_comm (g q.i) (g q.j)]

end CutOverlaps.Line.SwapPair

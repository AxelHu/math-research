import CutOverlaps.ConformalReflections
import Mathlib.NumberTheory.FrobeniusNumber

/-! An additive spelling spectrum fills all sufficiently large multiples of its gcd. A zero-length word is not required. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps

namespace Spelling

variable {G : Type*} [Mul G] {D : ℕ → Set G}

/-- Any set of available lengths suffices. No finite generation is required. -/
theorem padding (concat : ∀ {i j A B}, A ∈ D i → B ∈ D j → A*B ∈ D (i+j))
    (s : Set ℕ) (hit : ∀ n ∈ s, (D n).Nonempty) :
    ∃ L : ℕ, ∀ n ≥ L, Nat.setGcd s ∣ n → (D n).Nonempty := by
  obtain ⟨N,event⟩ := Nat.exists_mem_closure_of_ge s
  refine ⟨N+1,fun n hn div => ?_⟩
  have rule : ∀ t ∈ AddSubmonoid.closure s, t = 0 ∨ (D t).Nonempty := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem k h => exact Or.inr (hit k h)
    | zero => exact Or.inl rfl
    | add i j _ _ u v =>
      rcases u with rfl | ⟨A,hA⟩
      · simpa only [zero_add] using v
      rcases v with rfl | ⟨B,hB⟩
      · exact Or.inr ⟨A,by simpa using hA⟩
      exact Or.inr ⟨_,concat hA hB⟩
  exact (rule n (event n (by omega) div)).resolve_left (by omega)

end Spelling

end CutOverlaps
end

/-! Section 6.4.3 in the degree-uniform, spelled-length formulation. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps

namespace PlaceSelect.Flags.Escape

variable {ι : Type*} [Fintype ι]

/-- Every sufficiently large multiple of the gcd works, with one threshold
for all coefficients of either one-variable or two-variable polynomials. -/
theorem code_escape {D : ℕ → Set (Op ι)}
    (special : ∀ {n A}, A ∈ D n → SO A)
    (append : ∀ {i j A B}, A ∈ D i → B ∈ D j → A*B ∈ D (i+j))
    (dense : ZDense D) (dim : 3 ≤ Fintype.card ι) (t : ℕ) :
    let g := Nat.setGcd {n | (D n).Nonempty}
    ∃ N : ℕ, ∀ n ≥ N, g ∣ n →
      (∀ p : Test ι, p.totalDegree ≤ t → ∀ X, SO X → evalP p X ≠ 0 →
        ∃ A ∈ D n, evalP p A ≠ 0) ∧
      (∀ p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ, p.totalDegree ≤ t →
        ∀ X Y, SO X → SO Y → evalPair p X Y ≠ 0 →
          ∃ A ∈ D n, ∃ B ∈ D n, evalPair p A B ≠ 0) := by
  let g := Nat.setGcd {n | (D n).Nonempty}
  have levels : Graded D g := ⟨special,fun {_ A} h => Nat.setGcd_dvd_of_mem
    (show _ ∈ {n | (D n).Nonempty} from ⟨A,h⟩),append,Spelling.padding append _ fun _ h => h⟩
  obtain ⟨U,u⟩ := levels.full dense dim t
  obtain ⟨V,v⟩ := levels.pair dense dim t
  refine ⟨max U V,fun n hn gn => ⟨?_,v n (le_of_max_le_right hn) gn⟩⟩
  intro p h X x ne
  by_contra! zero
  exact ne (u n (le_of_max_le_left hn) gn p h zero X x)

end PlaceSelect.Flags.Escape

end CutOverlaps
end

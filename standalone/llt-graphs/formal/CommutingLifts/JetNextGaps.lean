module
public import CommutingLifts.JetNextDistance
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Pieri sinks at any two prescribed positive degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Pieri
namespace Gap
def caps (a b : ℕ) : Fin 3 → ℕ := ![a, b+1, a+b]
def start (a b : ℕ) : Fin 3 → ℕ := ![a, b, 0]
def early (a b : ℕ) : Fin 3 → ℕ := ![0, b+1, a-1]
def late (a b : ℕ) : Fin 3 → ℕ := ![0, 0, a+b]

variable {a b : ℕ}

lemma fits (a b : ℕ) :
    bounded (caps a b) (start a b) ∧ bounded (caps a b) (early a b) ∧
    bounded (caps a b) (late a b) := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    simp [caps, start, early, late]
  omega

lemma sizes (ha : 0 < a) (b : ℕ) :
    size (start a b) = a+b ∧ size (early a b) = a+b ∧ size (late a b) = a+b := by
  simp [size, start, early, late, Fin.sum_univ_succ]
  omega

theorem attain (ha : 0 < a) (b : ℕ) :
    Path (caps a b) (start a b) (early a b) a ∧
    Path (caps a b) (start a b) (late a b) (a+b) ∧
    dist (start a b) (early a b) = a ∧ dist (start a b) (late a b) = a+b := by
  obtain ⟨hs,he,hl⟩ := fits a b
  obtain ⟨ss,se,sl⟩ := sizes ha b
  have h₁ := shortest hs he (se.trans ss.symm)
  have h₂ := shortest hs hl (sl.trans ss.symm)
  have e : dist (start a b) (early a b) = a := by
    simp [dist, start, early, Fin.sum_univ_succ]
    omega
  have l : dist (start a b) (late a b) = a+b := by
    simp [dist, start, late, Fin.sum_univ_succ]
  rw [e] at h₁
  rw [l] at h₂
  exact ⟨h₁,h₂,e,l⟩

theorem socle (ha : 0 < a) (b : ℕ) :
    Sink (caps a b) (start a b) (early a b) ∧
    Sink (caps a b) (start a b) (late a b) := by
  obtain ⟨_,he,hl⟩ := fits a b
  obtain ⟨_,se,sl⟩ := sizes ha b
  constructor
  · rw [stable_sink he 2 rfl se.le]
    intro i
    fin_cases i <;> simp [start, early]
  · rw [stable_sink hl 2 rfl sl.le]
    intro i
    fin_cases i <;> simp [start, late]
end Gap
end Pieri

end JetNext

end
end CommutingLifts

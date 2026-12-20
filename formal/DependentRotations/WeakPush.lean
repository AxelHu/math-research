import DependentRotations.WeakLaw

/-!
# Pushing a finite draw onto the word it spells

The source is indexed by ordinary lists. Words of a fixed length n are
enumerated by functions out of Fin n. Splitting the mass is exact even
when many draws give the same word.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset
open scoped Classical

variable {α U V : Type*} [Fintype U] [Fintype V] {m n : ℕ}

def wordMass (p : U → ℝ) (F : U → List α) (w : List α) : ℝ :=
  ∑ u, if F u = w then p u else 0

theorem wordMass_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (F : U → List α) (w : List α) : 0 ≤ wordMass p F w :=
  sum_nonneg fun u _ => by split <;> simp [hp]

theorem wordMass_append (p : U → ℝ) (q : V → ℝ) (F : U → List α) (G : V → List α)
    (v w : List α) (hl : ∀ u, (F u).length = v.length) :
    wordMass (pairWeight p q) (fun a => F a.1 ++ G a.2) (v ++ w) =
      wordMass p F v * wordMass q G w := by
  unfold wordMass
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  have he : F u ++ G a = v ++ w ↔ F u = v ∧ G a = w :=
    ⟨fun h => List.append_inj h (hl u), fun h => by rw [h.1, h.2]⟩
  by_cases h : F u = v <;> by_cases k : G a = w <;> simp [he, h, k, pairWeight]

theorem spelling {w : List α} (hw : w.length = n) :
    ∃ a : Fin n → α, List.ofFn a = w := by
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

variable [Fintype α]

def marginal (p : List α → ℝ) (n : ℕ) (w : Fin n → α) : ℝ := p (List.ofFn w)

theorem wordMass_marginal (p : List α → ℝ) (w : List α) (hw : w.length = n) :
    wordMass (marginal p n) List.ofFn w = p w := by
  obtain ⟨a, ha⟩ := spelling hw
  rw [← ha]
  simp [wordMass, marginal, List.ofFn_inj]

theorem wordMass_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : U → ℝ) (F : U → List α) (hF : ∀ u, (F u).length = n) (f : List α → E) :
    ∑ a : Fin n → α, wordMass p F (List.ofFn a) • f (List.ofFn a) =
      ∑ u, p u • f (F u) := by
  simp only [wordMass, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  obtain ⟨a, ha⟩ := spelling (hF u)
  rw [← ha]
  simp [List.ofFn_inj, ite_smul]

theorem Weights.push {p : U → ℝ} (hp : Weights p)
    (F : U → List α) (hF : ∀ u, (F u).length = n) :
    Weights (marginal (wordMass p F) n) := by
  refine ⟨fun _ => wordMass_nonneg hp.nonneg _ _, ?_⟩
  simpa only [marginal, smul_eq_mul, mul_one, hp.total] using
    wordMass_sum p F hF (fun _ => (1:ℝ))

end DependentRotations.Mixing

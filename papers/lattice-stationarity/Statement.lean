import LatticeStationarity

/-!
Reader-facing statements. An interval is its list of digits
(lowest power first) followed by a number of unused positions.
The last gap is never constrained. All evaluations below use
only List, ordinary field operations, and number-field places.
-/

noncomputable section

namespace TestIntervals

open NumberField

variable {L : Type*} [Field L]

def eval (β : L) (a : List L) : L := a.foldr (fun x z => x + β*z) 0

def assemble (l : List (List L × ℕ)) : List L :=
  l.flatMap (fun p => p.1 ++ List.replicate p.2 0)

private theorem eval_eq (β : L) (a : List L) :
    eval β a = LatticeStationarity.value β a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change x + β * eval β a = x + β * LatticeStationarity.value β a
    rw [ih]

private theorem assemble_eq (l : List (List L × ℕ)) :
    assemble l = LatticeStationarity.concatenate l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,g⟩ := p
    unfold assemble at *
    rw [List.flatMap_cons, ih, List.append_assoc]
    rfl

theorem complex_digits {β : ℂ} (hn : β ≠ 0) (hc : ‖β‖ < 1) (S : Finset ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (l : List (List ℂ × ℕ)),
      (∀ p ∈ l, (∀ x ∈ p.1, x ∈ S) ∧ p.1.length ≤ N) →
      (∀ p ∈ l.dropLast, A * (1 + Real.log (N+1)) < (p.2 : ℝ)) →
      eval β (assemble l) = 0 → ∀ p ∈ l, eval β p.1 = 0 := by
  simp only [eval_eq,assemble_eq]
  exact LatticeStationarity.digit_intervals hn hc S

theorem transcendental_digits {β : ℂ} (ht : Transcendental ℚ β) (S : Finset ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ l : List (List ℂ × ℕ),
      (∀ p ∈ l, ∀ x ∈ p.1, x ∈ S) →
      (∀ p ∈ l.dropLast, A < (p.2 : ℝ)) →
      eval β (assemble l) = 0 → ∀ p ∈ l, eval β p.1 = 0 := by
  simp only [eval_eq,assemble_eq]
  exact LatticeStationarity.transcendental_intervals ht S

variable {K : Type*} [Field K] [NumberField K]

def s (β : K) : ℕ :=
  ∑ v : InfinitePlace K, if v β = 1 then v.mult else 0

def exponent (β : K) : ℝ :=
  -Real.log ((∏ v : InfinitePlace K, min (v β) 1 ^ v.mult) *
    ∏ᶠ v : FinitePlace K, min (v β) 1)

theorem positive_exponent {β : K} (hn : β ≠ 0) (w : InfinitePlace K) (hw : w β < 1) :
    0 < exponent β :=
  LatticeStationarity.log_pos hn w hw

theorem algebraic_digits (φ : K →+* L) {β : K} (hn : β ≠ 0)
    (w : InfinitePlace K) (hw : w β < 1) (S : Finset L) :
    ∃ A : ℝ, 0 < A ∧ ∀ l : List (List L × ℕ),
      (∀ p ∈ l, ∀ x ∈ p.1, x ∈ S) →
      (∀ p ∈ l.dropLast,
        A + s β / exponent β * Real.log (p.1.length+1) < (p.2 : ℝ)) →
      eval (φ β) (assemble l) = 0 → ∀ p ∈ l, eval (φ β) p.1 = 0 := by
  simp only [eval_eq,assemble_eq]
  exact LatticeStationarity.sharp_intervals φ hn w hw S

#print axioms complex_digits
#print axioms transcendental_digits
#print axioms positive_exponent
#print axioms algebraic_digits

end TestIntervals

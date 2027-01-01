import RMMode
import RMWitness

/-! # From a plateau to a witness set, and cancellation by three levels -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


variable {ε z : ℝ}

/-- The observed cap increment and the first two values of a particular
solution suffice. The product on the right is also the increment forced
on the phase amplitude by translation through one period. -/
theorem plateau (r : Root ε z) {x b : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ n, defect ε x n = defect ε b n) {h : ℝ}
    (hp : h + x 1 - x 0 + |b 0| + |b 1| ≤ h/2) :
    h/2 ≤ (1-z)*(x 0-b 0) := by
  have he := remainder r hx hb hd 1
  rw [pow_one] at he
  linarith only [he,hp,le_abs_self (b 0),neg_le_abs (b 1)]

/-- From the observed cap inequality to the size of the witness.
The last hypothesis is the integrated upper estimate on the phase drift.
No pointwise sign of the derivative is assumed. -/
theorem plateau_witness (r : Root ε z) {x b : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ n, defect ε x n = defect ε b n) {h volume : ℝ} (hh : 0 < h)
    (hp : h + x 1 - x 0 + |b 0| + |b 1| ≤ h/2)
    (hvar : (1-z)*(x 0-b 0) ≤ h/4 + 4*h*volume + h/8) :
    1/32 ≤ volume :=
  witness_width hh ((plateau r hx hb hd hp).trans hvar)

/-- Cancellation of the slow homogeneous mode by the three-level
operator after centering. The displayed identity
also applies to any remainder with a geometric leading term. -/
theorem filtered (r : Root ε z) (A : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    quadratic ε (fun k ↦ A*z^k+b k) n = quadratic ε b n := by
  unfold quadratic
  simp only [pow_add,pow_one]
  linarith only [congrArg (fun x : ℝ ↦ A*z^n*x) r.quadratic]

/-- In the rare-step model the filter is positive and nontrivial. -/
theorem positive_filter (r : Root ε z) :
    0 < (1-ε)/2 ∧ 0 < 1-ε/2 ∧
    2*((1-ε)/2)+(1-ε/2) = ((1-ε)*4+ε)/2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [r.upper]

end RareSteps
end

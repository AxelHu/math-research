import FiniteHeightGrids

/-!
Standalone statements for the two budget conventions. The function
`direct` in Explicit.lean gives the row-mass expression for the quotient.
Here h is U raised to the power 1/p. The results hold whenever p and q
separately exceed one, in particular for the conjugate pair of the paper.
-/

open FiniteHeightGrids

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
variable {p q : ℝ} {w : I → ℝ}

example {m : I → ℕ} (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) (j : I) :
    ∃ x y, IsGreatest (direct p q w (fun A => ∀ i, (A i).card ≤ m i)) x ∧
      IsGreatest (direct p q w
        (fun A => ∀ i, (A i).card ≤ m i + if i = j then 1 else 0)) y ∧
      x < y :=
  finite_columns hp hq hw hm j

example {k : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hk : 0 < k) :
    ∃ x y, IsGreatest (direct p q w
        (fun A => ∃ B : Finset ℝ, B.card ≤ k ∧ A = fun _ => B)) x ∧
      IsGreatest (direct p q w
        (fun A => ∃ B : Finset ℝ, B.card ≤ k+1 ∧ A = fun _ => B)) y ∧
      x < y :=
  finite_shared hp hq hw hk

example {R : Type} [Fintype R] [Nonempty R]
    {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ} {m : I → ℕ}
    (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hm : ∀ i, 0 < m i) (hA : ∀ i, (A i).card ≤ m i) (j : I) :
    ∃ B : I → Finset ℝ, (∀ i, (B i).card ≤ m i + if i = j then 1 else 0) ∧
      improves p q w μ h B :=
  strict_column hp hq hw ha hm hA j

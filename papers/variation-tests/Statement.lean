import VariationTests

/-! Statement at the finite observation level, with the total cost
written in terms of word cell masses. -/

noncomputable section
open Finset Real VariationTests
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n b : ℕ} {C a : ℝ}

example {D Ω : Type*} [Fintype Ω]
    [Fintype D] [Nonempty D] [DecidableEq D]
    (d : ℕ → Ω → D) (pad : D) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a < 1)
    {v : ℕ → (Fin n → D) → D → E}
    (decay : ∀ i < n, ∀ j < n, lag i j < b →
      ∀ s t f e, |⟪v i s f, v j t e⟫_ℝ| ≤ C * a ^ lag i j)
    (zero : ∀ i < n, ∀ t, ∑ e, v i t e = 0) :
    (∑ x, w x * ‖∑ i ∈ range n, v i (suffix n pad d (i+1) x) (d i x)‖ ^ 2) ≤
      2 * n * (C * (2 / (1-a))) * (∑ x, w x) +
      8 * ((n/b+1 : ℕ) : ℝ) * (C * (2 / (1-a))) * (∑ x, w x *
        (n * log (Fintype.card D) +
          log (∑ z ∈ univ.filter (fun z =>
            (fun j : Fin n => d j.val z) = (fun j : Fin n => d j.val x)), w z) -
          log (∑ t, w t))) := by
  simpa only [wordKL, cell] using short_window d pad hw hb hC ha h1 decay zero

/- Before the digit-removal step, the following formulation requires
only the original branch estimates and the averaging identities. -/
example {D Ω : Type*} [Fintype Ω] [Fintype D] [Nonempty D] [DecidableEq D]
    {J : ℕ} {d : ℕ → Ω → D} {pad : D} {w : Ω → ℝ}
    {v : ℕ → ℕ → (Fin (2*J) → D) → D → E} {X : ℕ → ℕ → Ω → E}
    (hw : ∀ x, 0 ≤ w x) (hb : 0 < b) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (h1 : a < 1)
    (read : ∀ j < J, ∀ k < J, ∀ x,
      v j k (suffix (2*J) pad d (j+k+1) x) (d (j+k) x) = X j k x)
    (shift : ∀ j < J, ∀ k < J, ∀ x,
      blend (uniform D) (v j k (suffix (2*J) pad d (j+k+1) x)) = X j (k+1) x)
    (gram : ∀ i < J, ∀ j < J, lag i j ≤ 2*b → ∀ k < J, ∀ l < J,
      ∀ s t f g, |⟪v i k s f, v j l t g⟫_ℝ| ≤ C / b * a ^ (3*(lag i j+k+l)))
    (bound : ∀ i < J, ∀ k < J, ∀ s f, ‖v i k s f‖ ≤ a ^ (3*k))
    (tail : ∀ j < J, ∀ x, ‖X j J x‖ ≤ a ^ (3*J)) :
    (∑ x, w x * ‖∑ j ∈ range J, X j 0 x‖ ^ 2) ≤
      8 * J * branchConstant b C a * (∑ x, w x) +
      16 * ((2*J/b+1 : ℕ) : ℝ) * branchConstant b C a * wordKL (2*J) w d +
      2 * (J * a ^ (3*J)) ^ 2 * (∑ x, w x) :=
  finite_branch_moment hw hb hC ha h1
    (show Reduction J d pad v X from ⟨read, shift⟩) ⟨gram, bound⟩ tail

import MovingExceptions.Cofactor

/-! Extract a column at a scale proportional to the square root of
the sum of squares. Repeated column choices cause no difficulty. -/
noncomputable section
namespace MovingExceptions.Strips
open Matrix Finset

variable {k : ℕ} {I : Type*} [Fintype I]

def block (Z : I → Fin k → ℝ) (a : Fin k → I) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => Z (a j) i

def minors (Z : I → Fin k → ℝ) : ℝ :=
  ∑ a : Fin k → I, (block Z a).det^2

theorem scalar_factor {T q : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) :
    ∃ p : ℝ, 0 < p ∧ ∀ x : ℝ, 0 ≤ x → T*(q*(p*x))^2 ≤ x^2 := by
  let p := 1/((T+1)*(q+1))
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,hp,fun x hx => ?_⟩
  have he : (T+1)*((q+1)*(p*x)) = x := by
    unfold p
    field_simp
  calc
    _ ≤ (T+1)^2*(q*(p*x))^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg T]) (sq_nonneg _)
    _ ≤ (T+1)^2*((q+1)*(p*x))^2 := by gcongr; linarith
    _ = _ := by rw [← mul_pow,he]

/-- Both the constant and the order of quantifiers are uniform in
the frequency and in the choice of subspace giving the columns. -/
theorem minor_witness (k : ℕ) (I : Type*) [Fintype I] (B h : ℝ) (hl : 0 < h) :
    ∃ p : ℝ, 0 < p ∧ ∀ (Z : I → Fin k → ℝ) (θ : Fin k → ℝ) (x : ℝ),
      (∀ i a, |Z i a| ≤ B) → (∃ a, h ≤ |θ a|) → 0 ≤ x → x^2 < minors Z →
      ∃ i, p*x ≤ |∑ a, θ a * Z i a| := by
  classical
  obtain ⟨L,hL,hA⟩ := cofactor_bound k B
  let T : ℝ := Fintype.card (Fin k → I)
  let q := k * L / h
  obtain ⟨p,hp,hs⟩ := scalar_factor (T:=T) (q:=q)
    (by unfold T; positivity) (by unfold q; positivity)
  refine ⟨p,hp,?_⟩
  rintro Z θ x hz ⟨i,hi⟩ hx ht
  by_contra! hsmall
  apply ht.not_ge
  calc
    minors Z ≤ ∑ _ : Fin k → I, (q*(p*x))^2 := by
      apply sum_le_sum
      intro a _
      apply sq_le_sq.mpr
      apply le_trans _ (le_abs_self _)
      exact det_frequency (block Z a) θ i hl hi (hA _ (fun i j => hz (a j) i))
        (mul_nonneg hp.le hx) (fun j => (hsmall (a j)).le)
    _ = T*(q*(p*x))^2 := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ x^2 := hs _ hx

end MovingExceptions.Strips

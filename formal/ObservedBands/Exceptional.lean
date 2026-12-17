import TangentBands.Schur

/-! Frequency-dependent exceptional strips. Each row is allowed its own
choice of extra projection; the surviving prefix weights are the same
for all frequencies. -/

namespace ObservedBands

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem strips (w : I → ℝ) (f : I → ℝ)
    (E : J → I → ℝ) {a b δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ δ)
    (row : ∀ i, f i ≤ δ + ∑ j, E j i)
    (cap : ∑ i, w i ≤ a) (bad : ∀ j, ∑ i, w i * E j i ≤ b) :
    ∑ i, w i*f i ≤ a*δ + (Fintype.card J : ℝ)*b := by
  calc
    _ ≤ ∑ i, w i*(δ + ∑ j, E j i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hw i)
    _ = (∑ i, w i)*δ + ∑ j, ∑ i, w i * E j i := by
      simp only [mul_add,mul_sum,sum_add_distrib,sum_mul]
      rw [sum_comm (s := univ) (t := univ) (f := fun i j => w i*E j i)]
    _ ≤ a*δ + ∑ _j : J, b :=
      add_le_add (mul_le_mul_of_nonneg_right cap hd) (sum_le_sum fun j _ => bad j)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem localized {R : Type*} [Fintype R]
    (w : I → ℝ) (f : R → I → I → ℝ)
    (E : R → I → J → I → ℝ) (g : R → I → ℝ)
    (v : R → I → I → ℂ)
    {a b δ M : ℝ} (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fn : ∀ r i j, 0 ≤ f r i j) (fs : ∀ r i j, f r i j = f r j i)
    (row : ∀ r i j, f r i j ≤ δ + ∑ k, E r i k j)
    (cap : ∑ i, w i ≤ a)
    (bad : ∀ r i k, ∑ j, w j * E r i k j ≤ b)
    (kernel : ∀ r i j, ‖v r i j‖ ≤ f r i j * g r i * g r j)
    (energy : ∀ i, ∑ r, (g r i)^2 ≤ M) :
    (∑ r, ‖∑ i, ∑ j, (↑(w i*w j):ℂ) * v r i j‖) ≤
      (a*δ+(Fintype.card J:ℝ)*b)*((∑ i,w i)*M) := by
  let C := a*δ+(Fintype.card J:ℝ)*b
  have hc : 0 ≤ C := add_nonneg (mul_nonneg ha hd) (mul_nonneg (Nat.cast_nonneg _) hb)
  calc
    _ ≤ ∑ r, C * ∑ i, w i * (g r i)^2 := by
      refine sum_le_sum fun r _ =>
        TangentBands.bilinear w (f r) (g r) (v r) hw (fn r) (fs r) ?_ (kernel r)
      exact fun i => strips w (f r i) (E r i) hw hd (row r i) cap (bad r i)
    _ = C * ∑ i, w i * ∑ r, (g r i)^2 := by
      rw [←mul_sum,sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (energy i) (hw i)

theorem strip_width {v v' p p' z w A B C : ℝ} (hp : |p-p'| ≤ A)
    (h : |B*(v-v') + (p-p') - z| ≤ C) (hb : 0 < B)
    (hw : B*w = B*v-z) :
    |w-v'| ≤ (C+A)/B := by
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm,← abs_of_pos hb,←abs_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hp).1,(abs_le.mp hp).2,hw]

end ObservedBands

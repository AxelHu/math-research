import SpectralSampling.Law

/-! Independent samples with the product law. -/

namespace SpectralSampling.Law
noncomputable section

variable {α : Type*} [Fintype α] (p : Law α) {n : ℕ}

def copies (n : ℕ) : Law (Fin n → α) where
  weight x := ∏ j, p.weight (x j)
  nonneg x := Finset.prod_nonneg (fun _ _ => p.nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => p.weight a)]
    simp [p.total]

theorem expectation_product (f : Fin n → α → ℂ) :
    (p.copies n).cavg (fun x => ∏ j, f j (x j)) = ∏ j, p.cavg (f j) := by
  simp only [cavg, copies, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (p.weight a : ℂ) * f i a)).symm

theorem single_coordinate (i : Fin n) (f : α → ℂ) :
    (p.copies n).cavg (fun x => f (x i)) = p.cavg f := by
  have h := p.expectation_product (fun j a => if j = i then f a else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  rw [Fintype.prod_eq_single i]
  · simp
  · intro j hj
    simp only [hj, if_false, cavg_const]

theorem separate_coordinates (i j : Fin n) (hij : i ≠ j) (f g : α → ℂ) :
    (p.copies n).cavg (fun x => f (x i) * g (x j)) = p.cavg f * p.cavg g := by
  have h := p.expectation_product (fun k a =>
    (if k = i then f a else 1) * (if k = j then g a else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  have he (k : Fin n) :
      p.cavg (fun a => (if k = i then f a else 1) * (if k = j then g a else 1)) =
      (if k = i then p.cavg f else 1) * (if k = j then p.cavg g else 1) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    by_cases hj : k = j
    · subst k
      simp [hi]
    simp only [hi, hj, if_false, one_mul, cavg_const]
  simp only [he, Finset.prod_mul_distrib]
  simp

end
end SpectralSampling.Law

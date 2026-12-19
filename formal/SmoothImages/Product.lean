import SmoothImages.Functional

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

theorem functional_av (p X : ι → ℝ) :
    functional p X = av p (fun i => X i * log (X i)) - av p X * log (av p X) := rfl

theorem functional_split {p : ι → ℝ} {r : Ω → ℝ} {q W : Γ → ℝ} (f : ι → Ω → Γ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hr : ∀ j, 0 < r j) (ht : ∑ j, r j = 1) (hW : ∀ z, 0 < W z)
    (hq : ∀ X, av q X = av p (fun i => av r (fun j => X (f i j)))) :
    functional q W ≤ av p (fun i => functional r (fun j => W (f i j))) +
        av r (fun j => functional p (fun i => W (f i j))) := by
  have hj := functional_jensen (W := fun i j => W (f i j)) hp hs hr ht (fun i j => hW (f i j))
  refine le_trans ?_ (add_le_add (le_refl _) hj)
  simp only [functional_av, hq, av_sub]
  exact le_of_eq (by ring)

def productWeight (p : ι → ℝ) (n : ℕ) (x : Fin n → ι) : ℝ := ∏ k, p (x k)

variable {p : ι → ℝ} {n : ℕ}

omit [Fintype ι] in
theorem productWeight_pos (hp : ∀ i, 0 < p i) (n : ℕ) (x : Fin n → ι) :
    0 < productWeight p n x := Finset.prod_pos fun _ _ => hp _

def prepend (i : ι) (x : Fin n → ι) : Fin (n + 1) → ι := Fin.cons i x

theorem product_av (p : ι → ℝ) (X : (Fin (n + 1) → ι) → ℝ) :
    av (productWeight p (n + 1)) X =
      av p (fun i => av (productWeight p n) (fun x => X (prepend i x))) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => ι)
  simp only [av]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change productWeight _ _ (prepend i x) * X (prepend i x) = _
  rw [productWeight, Fin.prod_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ, productWeight, mul_assoc]

theorem productWeight_sum (hs : ∑ i, p i = 1) (n : ℕ) :
    ∑ x, productWeight p n x = 1 := by
  induction n with
  | zero => simp [productWeight]
  | succ n ih =>
      have h := product_av p (fun _ : Fin (n + 1) → ι => (1 : ℝ))
      simp only [av, mul_one, ih, hs] at h
      exact h

def risk (p : ι → ℝ) (W : (Fin n → ι) → ℝ) (k : Fin n) : ℝ :=
  av (productWeight p n) fun x => functional p fun b => W (Function.update x k b)

omit [Fintype ι] in
theorem change_head (i b : ι) (x : Fin n → ι) :
    Function.update (prepend i x) 0 b = prepend b x := by
  unfold prepend
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · simp [Fin.succ_ne_zero]

omit [Fintype ι] in
theorem change_tail (i b : ι) (x : Fin n → ι) (k : Fin n) :
    Function.update (prepend i x) k.succ b = prepend i (Function.update x k b) := by
  unfold prepend
  funext l
  refine Fin.cases ?_ (fun j => ?_) l
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero k)), Fin.cons_zero, Fin.cons_zero]
  · by_cases h : j = k
    · subst j
      simp only [Function.update_self, Fin.cons_succ]
    · simp [h]

end SmoothImages

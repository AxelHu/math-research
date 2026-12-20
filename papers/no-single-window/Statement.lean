import NoSingleWindow

/-! Reader statements for the finite construction and the scale reduction.
External dimension theorems and the analytic covering estimates are used
in the manuscript. They are not axioms of this library. -/

namespace NoSingleWindow.Statement
open NoSingleWindow

theorem exact_count (d n : ℕ) :
    let C : Set (Fin n → ℕ × ℕ) :=
      {y | ∃ (a p : ℕ → ℕ), a 0 = 0 ∧
        (∀ k ≤ n, a k ≤ 1 ∧ a k + p k ≤ d) ∧
        ∀ i : Fin n, y i = (a (i.val+1), p (i.val+1) + p i.val)}
    C.Finite ∧ C.ncard = (d+1) * (2*d+1)^n - d * (2*d-1)^n :=
  count_letters d n

theorem distinct {u v e f d i : ℕ} (p : Plan)
    (hu : p.active u) (hv : p.active v) (he : p.shift e) (hf : p.shift f)
    (hu₀ : d * p.start u ≤ i) (hu₁ : i < d * (p.start u + 1))
    (hv₀ : d * p.start v ≤ i) (hv₁ : i < d * (p.start v + 1))
    (hit : u+e = v+f) : u = v ∧ e = f :=
  p.unique_correction hu hv he hf hu₀ hu₁ hv₀ hv₁ hit

theorem exact_release (d t a s : ℕ) (ha : a ≤ 1) (hs : a+s ≤ 2*d) :
    ∃ (c : ℕ) (z e : ℕ → ℕ), a+c ≤ d ∧ c + z (d+t) = s ∧
      (∀ i, i ≤ d+t → e i ≤ 1 ∧ z i + e i ≤ d) ∧
      (∀ i, d < i → i ≤ d+t → e i = 0) ∧
      ∀ x lam : ℝ,
        lam * energy z e x (d+t) + (a + lam * (1+x) * c) * x^(d+t) =
        lam * centre d x (d+t) + (a + lam * s + lam * x * c) * x^(d+t) :=
  weighted_release d t a s ha hs

theorem obstruction {F : ℝ → ℝ → ℝ} {s : ℝ} {w : ℝ → ℝ} {N r T : ℕ → ℝ}
    (bounds : Estimates F s N r T) (width : Width w) : ¬ Split F w s :=
  no_split bounds width

#print axioms exact_count
#print axioms distinct
#print axioms exact_release
#print axioms obstruction

end NoSingleWindow.Statement

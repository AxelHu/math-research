import TableFrequencies.Strips

/-! Integer costs for a finite optimization may be encoded by an arbitrary
observable, including the set of all ties. Only one-sided upper strips can
change this observable. -/

noncomputable section
namespace TableFrequencies

def predicted (x : ℝ) : ℕ := ⌈3*(x-1)/2⌉₊

def threshold (k : ℕ) : ℝ := 1+2*k/3

theorem predicted_le {x : ℝ} {k : ℕ} :
    predicted x ≤ k ↔ x ≤ threshold k := by
  rw [predicted, Nat.ceil_le, threshold]
  constructor <;> intro h <;> linarith only [h]

theorem upper_strip {x δ : ℝ} {j : ℕ}
    (hl : predicted (x-δ) ≤ j) (hu : j ≤ predicted x) (he : j ≠ predicted x) :
    0 < x - threshold j ∧ x - threshold j ≤ δ := by
  have hlo := predicted_le.mp hl
  have hhi : threshold j < x :=
    lt_of_not_ge (fun h => he (le_antisymm hu (predicted_le.mpr h)))
  exact ⟨sub_pos.mpr hhi,by linarith only [hlo]⟩

variable {ι σ : Type*} {d : ℕ}

def gaps (D : ι → ℕ → ℝ) (q : ι × ℕ) (t : ℕ) := D q.1 t - threshold q.2

def encode (g : ℕ → (ι → ℕ) → σ) (J : ι → ℕ → ℕ) (t : ℕ) :=
  g t (fun i => J i t)

def model (g : ℕ → (ι → ℕ) → σ) (D : ι → ℕ → ℝ) (t : ℕ) :=
  g t (fun i => predicted (D i t))

theorem disagreement_strip {g : ℕ → (ι → ℕ) → σ} {D : ι → ℕ → ℝ}
    {J : ι → ℕ → ℕ} {t : ℕ} {δ : ℝ}
    (h : ∀ i, predicted (D i t-δ) ≤ J i t ∧ J i t ≤ predicted (D i t))
    (he : disagree (encode g J) (model g D) t) :
    strip (gaps D) δ t := by
  have hn : ¬ ∀ i, J i t = predicted (D i t) := by
    intro hh
    exact he (congrArg (g t) (funext hh))
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨(i,J i t),upper_strip (h i).1 (h i).2 hi⟩

/-- Every model word frequency transfers to the true optimization,
assuming only the charge sandwich and arbitrarily thin fixed strips. -/
theorem coded_frequencies {g : ℕ → (ι → ℕ) → σ} {D : ι → ℕ → ℝ}
    {J : ι → ℕ → ℕ} {word : Fin d → σ} {ρ C : ℝ} {N : ℕ}
    (h : ∀ t, N ≤ t → ∀ i,
      predicted (D i t-C/t) ≤ J i t ∧ J i t ≤ predicted (D i t))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ μ : ℝ,
      0 < δ ∧ μ ≤ ε ∧ UniformFrequency (strip (gaps D) δ) μ)
    (hy : UniformFrequency (wordAt (model g D) word) ρ) :
    UniformFrequency (wordAt (encode g J) word) ρ := by
  apply frequency_from_strips (C := C) (N := N) _ hf hy
  exact fun t ht => disagreement_strip (h t ht)

end TableFrequencies

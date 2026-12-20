import AnalyticOverlaps.LimitOrder

/-! Use the Section 4 report in its original composition order. The
generic Section 5 estimate already uses the outermost-first order. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ I S : Type} [Fintype Λ] [MetricSpace I] [CompactSpace I]

omit [Fintype Λ] in
lemma reverse_reverse (n : ℕ) (w : Row Λ n) :
    reverseWord Λ n (reverseWord Λ n w) = w := by
  funext i
  simp [reverseWord]

lemma reverse_info (p : Λ → ℝ) (n : ℕ) (R : Row Λ n → S) :
    info (wordLaw p n) (R ∘ reverseWord Λ n) = info (wordLaw p n) R := by
  have h := push_entropy (reverseWord Λ n) (wordLaw p n) R (fun _ => ())
  rw [reverse_law] at h
  exact h.symm

/-- The report hypothesis at one positive integer exponent. Both its
entropy and its accuracy refer to the word in the random walk order. -/
def DoubleReport (p : Λ → ℝ) (f : Λ → C(I,I)) (j : ℕ) (s : ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ T : Type, ∃ R : Row Λ n → T,
      info (wordLaw p n) R ≤ n*s + err n ∧
      ∀ x y, R y = R x → dist (randomMap f n y) (randomMap f n x) ≤ tiny (↑(2^(j*n) : ℕ))

variable {p : Λ → ℝ} {f : Λ → C(I,I)} {s : ℝ} {a : ℕ}

theorem DoubleReport.initial (hi : DoubleReport p f (a+1) s) :
    InitialInput p (value f) a s := by
  obtain ⟨err, hlim, h⟩ := hi
  refine ⟨err, hlim, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨T, R, hR, hd⟩ := hn
  refine ⟨T, R ∘ reverseWord Λ n, (reverse_info p n R).trans_le hR, ?_⟩
  intro x y he
  have hdist := hd (reverseWord Λ n x) (reverseWord Λ n y) he
  simp only [randomMap, Function.comp_apply, reverse_reverse] at hdist
  simp only [Subtype.dist_eq, value, Set.rangeFactorization_coe, scale, budget, width,
    pow_zero, mul_one]
  exact hdist

lemma cube_value {e : ℕ → ℝ} {c C J : ℝ}
    (h : CubeBudget p (A := fun _ => C(I,I)) (mapWord f) e c C J) :
    CubeBudget p (value f) e c C J := h

end AnalyticOverlaps.Limit

import CompactOrbit.Coincidence

/-!
# Exact finite-word readings and a common countable family

Zero-probability terms cause no difficulty in the definition. The positive
weight case will be used to prove a quantitative rate bound.
-/

noncomputable section

open Filter Topology
open scoped Classical

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Mass of one exact projected map, pooling all spellings giving that map. -/
def pool {I : Type*} [Fintype I] (w : I → ℝ) (f : I → E → E)
    (Q : Submodule ℝ E) (i : I) : ℝ :=
  ∑ j, if reading Q (f j) = reading Q (f i) then w j else 0

/-- Shannon entropy in nats evaluated on spellings, after pooling. -/
def entropy {I : Type*} [Fintype I] (w : I → ℝ) (f : I → E → E)
    (Q : Submodule ℝ E) : ℝ :=
  ∑ i, w i * -Real.log (pool w f Q i)

variable {W : ℕ → Type*} [∀ n, Fintype (W n)]
    {G : Subgroup (E ≃ₗ[ℝ] E)} {R F : Submodule ℝ E → ℝ}
    {w : ∀ n, W n → ℝ} {f : ∀ n, W n → E → E} {χ : ℝ}

def Rates (G : Subgroup (E ≃ₗ[ℝ] E)) (w : ∀ n, W n → ℝ)
    (f : ∀ n, W n → E → E) (χ : ℝ) (R : Submodule ℝ E → ℝ) : Prop :=
  ∀ Q, Stable G Q →
    Tendsto (fun n => entropy (w n) (f n) Q / (n * χ)) atTop (𝓝 (R Q))

def wordTest (G : Subgroup (E ≃ₗ[ℝ] E)) (f : ∀ n, W n → E → E)
    (i : Σ n, W n × W n) : Submodule ℝ E :=
  acceptance G (f i.1 i.2.1) (f i.1 i.2.2)

omit [FiniteDimensional ℝ E] [∀ n, Fintype (W n)] in
theorem stable_wordTest (ho : OrthogonalAction G) (f : ∀ n, W n → E → E) :
    ∀ i, Stable G (wordTest G f i) :=
  fun _ => stable_acceptance ho _ _

theorem Rates.reads (h : Rates G w f χ R) (ho : OrthogonalAction G) :
    Reads G (wordTest G f) R := by
  intro Q U hq hu htests
  have hpool : ∀ n i, pool (w n) (f n) Q i = pool (w n) (f n) U i := by
    intro n i
    apply Finset.sum_congr rfl
    intro j _
    have hh := htests ⟨n, j, i⟩
    change Q ≤ acceptance G (f n j) (f n i) ↔ U ≤ acceptance G (f n j) (f n i) at hh
    rw [acceptance_iff ho hq, acceptance_iff ho hu] at hh
    simp only [hh]
  have he : ∀ n, entropy (w n) (f n) Q = entropy (w n) (f n) U :=
    fun n => Finset.sum_congr rfl (fun i _ => by rw [hpool n i])
  apply tendsto_nhds_unique _ (h U hu)
  simpa only [he] using h Q hq

theorem Rates.exact (h : Rates G w f χ R) (ho : OrthogonalAction G)
    (p : Profile F) (b : OrbitBound G F) (c : ComponentInf G F R) :
    (catalogue (wordTest G f)).Countable ∧ Formula F R (catalogue (wordTest G f)) :=
  ⟨catalogue_countable _, exact_formula p b c (stable_wordTest ho f) (h.reads ho)⟩

end CompactOrbit

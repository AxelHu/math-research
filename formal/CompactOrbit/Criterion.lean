import CompactOrbit.RateGap
import CompactOrbit.Uniform

/-!
# Orbit tests and the common exact table

G stands for the group acting on the component formula, H for any subgroup.
The normalization divides natural-log entropy by the mean contraction loss
in natural logarithms. No positivity or minimum-attainment premise is needed.
-/

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {G H : Subgroup (E ≃ₗ[ℝ] E)} {R F : Submodule ℝ E → ℝ}
  {V : Submodule ℝ E} {table : Set (Submodule ℝ E)}

/-- With a margin no larger than one, all the intersection tests use exactly
the same margin as the original orbit tests. As in the qualitative version,
zero intersections are handled separately. -/
theorem formula_gap_iff (p : Profile F) (hf : Formula F R table) (hHG : H ≤ G)
    (hi : ∀ Q ∈ table, Stable G Q) (h0 : 0 ≤ R ⊥)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hpos : ∀ Q ∈ table, Q ≠ ⊥ → ε ≤ R Q) :
    (∀ U ≤ V, U ≠ ⊥ → dim U + ε ≤ F (hull H U)) ↔
      Avoids H V ∧ ∀ Q ∈ table, V ⊓ Q ≠ ⊥ → dim (V ⊓ Q) + ε ≤ R Q := by
  constructor
  · intro h
    have hs : Strict H F V :=
      fun U hu hn => (lt_add_of_pos_right _ he).trans_le (h U hu hn)
    refine ⟨hs.avoids p.cap, ?_⟩
    intro Q hq hn
    have hle : hull H (V ⊓ Q) ≤ Q := hull_le inf_le_right ((hi Q hq).subgroup hHG)
    apply (h _ inf_le_left hn).trans
    simpa [cost, inf_eq_left.mpr hle] using hf.lower (hull H (V ⊓ Q)) Q hq
  · rintro ⟨ha, ht⟩ U hu hn
    obtain ⟨Q, hq, hw⟩ := hf.attains (hull H U)
    rw [hw, cost]
    have hd := quotient_mono (show U ≤ hull H U from le_hull) Q
    by_cases hdis : U ⊓ Q = ⊥
    · by_cases hz : Q = ⊥
      · subst Q
        simp only [inf_bot_eq, dim_bot]
        linarith [ha.hull_step hu hn]
      rw [hdis, dim_bot] at hd
      linarith [hpos Q hq hz]
    · have hsub : U ⊓ Q ≤ V ⊓ Q := inf_le_inf hu le_rfl
      have hv : V ⊓ Q ≠ ⊥ := fun heq => hdis (eq_bot_iff.mpr (hsub.trans_eq heq))
      linarith [ht Q hq hv, dim_mono hsub]

variable {I : Type*} [Fintype I] {b : Blocks I E} {χ : ℝ}

/-- The common family only involves finitely many equal-length pairs at a
time. It does not depend on the target, H, the weights or the rates. -/
def exactTable (G : Subgroup (E ≃ₗ[ℝ] E)) (b : Blocks I E) : Set (Submodule ℝ E) :=
  catalogue (wordTest G b.word)

/-- Joint conclusion for a Bernoulli system. Both analytic lower bounds can
be supplied in infimum form. Rates need only be given on stable planes. -/
theorem bernoulli_criterion (hg : b.Geometry) (ho : OrthogonalAction G)
    (hχ : 0 < χ) (hr : Rates G b.prob b.word χ R) (p : Profile F)
    (hb : OrbitBound G F) (hc : ComponentInf G F R) :
    (exactTable G b).Countable ∧
    (∀ Q ∈ exactTable G b, Stable G Q) ∧
    Formula F R (exactTable G b) ∧
    (∀ H ≤ G, ∀ V, Strict H F V ↔ Avoids H V ∧ Incidence R (exactTable G b) V) ∧
    (∃ c : ℝ, 0 < c ∧ (∀ Q, Stable G Q → Q ≠ ⊥ → c ≤ R Q) ∧
      ∀ H ≤ G, ∀ V, ∀ ε : ℝ, 0 < ε → ε ≤ c →
        ((∀ U ≤ V, U ≠ ⊥ → dim U + ε ≤ F (hull H U)) ↔
          Avoids H V ∧ ∀ Q ∈ exactTable G b, V ⊓ Q ≠ ⊥ → dim (V ⊓ Q) + ε ≤ R Q)) := by
  obtain ⟨hcount, hf⟩ := hr.exact ho p hb hc
  have hi := catalogue_stable (stable_wordTest ho b.word)
  obtain ⟨d, hd, hpos⟩ := hr.uniform_positive hχ hg
  have h0 := hc.upper stable_bot
  rw [p.zero] at h0
  refine ⟨hcount, hi, hf, ?_, min d 1, lt_min hd one_pos, ?_, ?_⟩
  · intro H hs V
    exact strict_iff hs hi hf p.cap h0 (fun Q hq hn => hd.trans_le (hpos Q (hi Q hq) hn))
  · exact fun Q hq hn => (min_le_left _ _).trans (hpos Q hq hn)
  · intro H hs V ε he he'
    exact formula_gap_iff p hf hs hi h0 he (he'.trans (min_le_right _ _))
      (fun Q hq hn => he'.trans ((min_le_left _ _).trans (hpos Q (hi Q hq) hn)))

end CompactOrbit

import AtomicProfiles.Family
import AtomicProfiles.FiniteMix

/-! Finite concentration lower bound in the actual circle model.
The finite horizon N is arbitrary. No decay hypothesis is needed. -/

noncomputable section
namespace AtomicProfiles
open Finset MeasureTheory SpectralThresholds Real

def sampled (m : ℕ) (s : ℕ → ℝ) (i : ℕ) := s (m*2^i-1)

lemma index_positive {m : ℕ} (hm : 2 ≤ m) (i : ℕ) :
    1 ≤ m*2^i-1 := by
  have := Nat.le_mul_of_pos_right m (show 0 < 2^i by positivity)
  omega

theorem finite_lower {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (s : ℕ → ℝ) (hs : ∀ r ≥ 1, 0 ≤ s r)
    (ha : AntitoneOn s (Set.Ici 1)) (N : ℕ) :
    ∃ μ : Measure Torus, IsProbabilityMeasure μ ∧ MeasurePreserving (times b) μ μ ∧
      μ.support.Finite ∧ (∀ r ≥ 1, bestSq μ (times b) first r ≤ s r) ∧
      ∀ A : Finset Torus, (A.card:ℝ) ≤ exp (m/16:ℝ) →
        ENNReal.ofReal ((1-exp (-1/8)) *
          min 1 (profile m N (sampled m s) / (2*wordConstant b))) ≤ μ (A:Set Torus)ᶜ := by
  let z := sampled m s
  have hz (i) : 0 ≤ z i := hs _ (index_positive hm i)
  have hmz : Antitone z := by
    intro i j hij
    exact ha (index_positive hm i) (index_positive hm j)
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) hij)) 1)
  obtain ⟨p,hp,hps,hf,hw,hlo,hd⟩ :=
    finite_masses hm (wordConstant_pos hb) hz hmz N
  let ν := family b m
  haveI hνp (i : ℕ) : IsProbabilityMeasure (ν i) := wordLaw_probability hb (load_lt hm i)
  have hν (i) : MeasurePreserving (times b) (ν i) (ν i) :=
    wordLaw_invariant hb (load_lt hm i)
  refine ⟨mixture ν p, mixture_probability ν hp hps hw, mixture_invariant ν hν,
    mixture_finite (ν := ν) ?_ hf, ?_, ?_⟩
  · intro i
    unfold ν family wordLaw
    rw [uniform_support (wordSet _ _ _).finite_toSet]
    exact Finset.finite_toSet _
  · intro r hr
    apply mixture_all_ranks ν hb hm hν _ _ hp hps hw hd _ _ ha hr
    · exact fun i => wordLaw_periodic hb (load_lt hm i)
    · exact fun i => wordLaw_energy hb (load_lt hm i) (load_bounds hm i).1
    · intro i
      unfold truncateErrors
      split
      · exact hz i
      · exact le_rfl
    · intro i
      unfold truncateErrors
      split
      · exact le_rfl
      · exact hz i
  · intro A hA
    have hc : 0 ≤ 1 - exp (-1/8) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlo hc)).trans
      (mixture_misses ν hp hps (sparse_misses hb hm A hA))

end AtomicProfiles

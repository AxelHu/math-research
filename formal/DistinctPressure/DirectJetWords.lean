import DistinctPressure.DirectWords
import DistinctPressure.DirectAffineFrame

/-! The Bernoulli construction of equal-length markers followed by
nonlinear identification of their polynomial perturbations. -/

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

namespace DistinctPressure

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The finite frames in V may be affinely normalized. The recovered
coefficients are those for the original, unnormalized charts. The analytic
germs in V are represented faithfully by restriction to K. -/
theorem bernoulli_marker_jet_recognition {K : Set ℝ} (hk : IsCompact K)
    (hc : IsPreconnected K) (read : V →ₗ[ℝ] (K → ℝ)) (hr : Function.Injective read)
    (p : Measure ι) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (T : ι → V →ₗ[ℝ] V) (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (d : ℕ) (F : (ℕ → ι) → Fin (d+1) → V) (hF : Continuous F)
    (hframe : ∀ ω, LinearIndependent ℝ (F ω))
    (hstep : ∀ i ω, Submodule.span ℝ (range (F (prependLetter (i, ω)))) =
      (Submodule.span ℝ (range (F ω))).map (T i))
    (B : ∀ n : ℕ, (Fin (n+1) → ι) → Fin (d+1) → V)
    (hlim : ∀ ω, Tendsto (fun n => B n (fun k => ω k)) atTop (𝓝 (F ω)))
    (A : ∀ n : ℕ, (Fin (n+1) → ι) → MarkerChart K)
    (α β : ∀ n : ℕ, (Fin (n+1) → ι) → ℝ)
    (hread : ∀ n w (j : Fin (d+1)) (x : K), read (B n w j) x =
      (α n w * (A n w).C x + β n w) ^ j.val / (α n w * deriv (A n w).C x))
    (s : ℕ) :
    ∃ a : Fin s → ℕ → ι, ∀ᶠ n in atTop,
      let b := fun i (k : Fin (n+1)) => a i k
      let c := fun i => A n (b i)
      Function.Injective b ∧
      LinearIndependent ℝ (markerField c (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ i, i ∈ l) →
        JetRecognition c (@Fin.val (d+1)) l := by
  obtain ⟨a, ha⟩ := independent_bernoulli_words p hp T ht hf F hF hframe hstep B hlim s
  refine ⟨a, ?_⟩
  filter_upwards [ha] with n hn
  let b := fun i (k : Fin (n+1)) => a i k
  let c := fun i => A n (b i)
  have hi : LinearIndependent ℝ (markerField c (@Fin.val (d+1))) := by
    apply independent_markerField_of_normalized c (α n ∘ b) (β n ∘ b)
    have he : normalizedField (n := d) c (α n ∘ b) (β n ∘ b) =
        read ∘ (fun z : Fin s × Fin (d+1) => B n (b z.1) z.2) := by
      ext z x
      exact (hread n (b z.1) z.2 x).symm
    rw [he]
    exact hn.2.2.map' read (LinearMap.ker_eq_bot.mpr hr)
  exact ⟨hn.1, hi, fun l hl hall => marker_jet_recognition hk hc c _ l hl hall hi⟩

end DistinctPressure

import Mathlib.Probability.ProductMeasure

/-! The iid source splits into its first symbol and the independent
tail. This cylinder proof follows the stationary source construction
in preprint 246, with no dependence on its local modules. -/

noncomputable section
namespace WeightedSpectrum.Affine
open MeasureTheory Set

variable {ι : Type*} [MeasurableSpace ι] (p : Measure ι) [IsProbabilityMeasure p]

/-- The first coordinate is the outermost letter. -/
def prependLetter (z : ι × (ℕ → ι)) : ℕ → ι
  | 0 => z.1
  | n + 1 => z.2 n

abbrev streamLaw : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ => p

theorem prependLetter_preserving :
    MeasurePreserving prependLetter (p.prod (streamLaw p)) (streamLaw p) := by
  have hm : Measurable (prependLetter (ι := ι)) := by
    apply measurable_pi_lambda
    rintro (_ | n)
    · exact measurable_fst
    · exact (measurable_pi_apply n).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let r := (s.erase 0).image Nat.pred
  have hr (j : ℕ) : j ∈ r ↔ j + 1 ∈ s := by
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hk0, hk'⟩ := Finset.mem_erase.mp hk
      change k.pred.succ ∈ s
      rwa [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)]
    · intro hj
      exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_erase.mpr ⟨by omega, hj⟩, rfl⟩
  have him : r.image Nat.succ = s.erase 0 := by
    ext j
    cases j with
    | zero => simp
    | succ j => simp [hr j]
  let A := if 0 ∈ s then t 0 else univ
  have he : prependLetter ⁻¹' Set.pi (↑s) t =
      A ×ˢ Set.pi (↑r) (fun n => t (n + 1)) := by
    ext z
    constructor
    · intro hz
      change ∀ j ∈ s, prependLetter z j ∈ t j at hz
      constructor
      · by_cases h : 0 ∈ s
        · simpa [A, h, prependLetter] using hz 0 h
        · simp [A, h]
      · intro j hj
        exact hz (j+1) ((hr j).mp hj)
    · rintro ⟨h₀, htail⟩
      change ∀ j ∈ s, prependLetter z j ∈ t j
      rintro (_ | j) hj
      · simpa [A, hj, prependLetter] using h₀
      · exact htail j ((hr j).mpr hj)
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i _ => ht i)), he,
    Measure.prod_prod, streamLaw, Measure.infinitePi_pi _ (fun _ _ => ht _)]
  have hprod : (∏ j ∈ r, p (t (j + 1))) = ∏ k ∈ s.erase 0, p (t k) := by
    rw [← him, Finset.prod_image (Nat.succ_injective.injOn)]
  rw [hprod]
  by_cases h : 0 ∈ s
  · simpa [A, h] using Finset.mul_prod_erase s (fun i => p (t i)) h
  · simp [A, h]

end WeightedSpectrum.Affine

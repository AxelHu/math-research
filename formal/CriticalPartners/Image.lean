import CriticalPartners.Mutual
import CriticalPartners.Energy
import Mathlib.MeasureTheory.Measure.Map

/-! The geometric input for singularity is a bound on the volume of the image
of one second-factor prefix after removal of a small first-factor exception.
The measure-theoretic argument does not require measurable images. -/

noncomputable section

namespace CriticalPartners

open MeasureTheory Finset Real Filter
open scoped Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν κ : Measure X} {f : Ω → X}

theorem common_image_split (hf : Measurable f)
    (hκ : κ ≤ μ.map f) (hν : κ ≤ ν) (B : Set Ω) :
    κ Set.univ ≤ ν (f '' B) + μ Bᶜ := by
  let U := toMeasurable ν (f '' B)
  have hcov : Set.univ ⊆ U ∪ Uᶜ := fun x _ => or_iff_not_imp_left.mpr (fun h => h)
  apply (measure_mono hcov).trans
  apply (measure_union_le U Uᶜ).trans
  apply add_le_add
  · apply (Measure.le_iff'.mp hν U).trans
    exact le_of_eq (measure_toMeasurable _)
  · apply (Measure.le_iff'.mp hκ _).trans
    rw [Measure.map_apply hf (measurableSet_toMeasurable _ _).compl]
    exact measure_mono (fun z hz hzB => hz (subset_toMeasurable ν _ ⟨z, hzB, rfl⟩))

theorem volume_union {α : Type*} (s : Finset α) (E : α → Set X)
    {a : ℝ} (ha : 0 ≤ a) (he : ∀ i ∈ s, ν (E i) ≤ ENNReal.ofReal a) :
    ν (⋃ i ∈ s, E i) ≤ ENNReal.ofReal ((s.card : ℝ) * a) := by
  apply (measure_biUnion_finset_le s E).trans
  apply (sum_le_sum he).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ha), sum_const, nsmul_eq_mul]

/-- Volume cost of a single second-factor prefix from a first-factor cover. -/
theorem prefix_volume {α : Type*} (s : Finset α) (E : α → Set X)
    {S R g K : ℝ} (hK : 0 ≤ K) (hc : (s.card : ℝ) ≤ (2 : ℝ) ^ (S + g))
    (he : ∀ i ∈ s, ν (E i) ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(S + R)))) :
    ν (⋃ i ∈ s, E i) ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (g - R)) := by
  apply (volume_union s E (by positivity) he).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K * (2 : ℝ) ^ (-(S + R)))).trans
  rw [mul_left_comm, ← rpow_add (by norm_num : (0 : ℝ) < 2),
    show S + g + -(S + R) = g - R by ring]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

theorem small_exception {read : Ω → ι → Bool} (hp : ∀ i, FairRange (p i)) (hr : PrefixBound μ read p)
    {E : Set Ω} {b : ℝ} (he : μ Eᶜ ≤ ENNReal.ofReal b)
    {R a A : ℝ} (hc : CoverCertificate p (R - a) a A) :
    μ {z | z ∈ E ∧ read z ∈ heavy p (R - a)}ᶜ ≤
      ENNReal.ofReal b + ENNReal.ofReal (exp (-(a ^ 2) / (16 * A))) := by
  let T := light p (R - a)
  have hsub : {z | z ∈ E ∧ read z ∈ heavy p (R - a)}ᶜ ⊆
      Eᶜ ∪ ⋃ x ∈ T, {z | read z = x} := by
    intro z hz
    by_cases h : z ∈ E
    · have hbad : read z ∉ heavy p (R - a) := fun hz' => hz ⟨h, hz'⟩
      have hl : read z ∈ T := by
        simp only [heavy, mem_filter, mem_univ, true_and, not_le] at hbad
        exact mem_filter.mpr ⟨mem_univ _, hbad⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨read z, hl, rfl⟩)
    · exact Or.inl h
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add he
  apply (measure_biUnion_finset_le T (fun x => {z | read z = x})).trans
  apply (sum_le_sum (fun x _ => hr x)).trans
  have hpos (x : ι → Bool) : 0 ≤ mass p x := (mass_pos hp x).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hpos x)]
  apply ENNReal.ofReal_le_ofReal
  unfold T
  linarith only [split_total p (R - a), hc.2]

theorem image_bound (hf : Measurable f) (hκ : κ ≤ μ.map f) (hν : κ ≤ ν)
    {read : Ω → ι → Bool} (hp : ∀ i, FairRange (p i)) (hr : PrefixBound μ read p)
    {E : Set Ω} {b : ℝ} (he : μ Eᶜ ≤ ENNReal.ofReal b)
    {R g a A K : ℝ} (hK : 0 ≤ K)
    (hvol : ∀ x, ν (f '' {z | z ∈ E ∧ read z = x}) ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ (g - R)))
    (hc : CoverCertificate p (R - a) a A) :
    κ Set.univ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (g - a)) +
      (ENNReal.ofReal b + ENNReal.ofReal (exp (-(a ^ 2) / (16 * A)))) := by
  apply (common_image_split hf hκ hν {z | z ∈ E ∧ read z ∈ heavy p (R - a)}).trans
  refine add_le_add ?_ (small_exception hp hr he hc)
  let U (x : ι → Bool) := f '' {z | z ∈ E ∧ read z = x}
  have hsub : f '' {z | z ∈ E ∧ read z ∈ heavy p (R - a)} ⊆
      ⋃ x ∈ heavy p (R - a), U x := by
    rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨read z, hz₂, z, ⟨hz₁, rfl⟩, rfl⟩
  apply (measure_mono hsub).trans
  apply (volume_union _ U (by positivity) (fun i _ => hvol i)).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ K * (2 : ℝ) ^ (g - R))).trans
  rw [mul_left_comm, ← rpow_add (by norm_num : (0 : ℝ) < 2),
    show R - a + (g - R) = g - a by ring]

end CriticalPartners

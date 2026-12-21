import SliceWindows.UniformEpoch

/-!
# One payment for all future observations

A posterior is specified by its defining conditional integral on each
observation sigma-algebra.  Starting probabilities need not be constant.
The first drop below a multiple of the starting probability is an observable
event at that time.  The estimate has no dependence on the horizon.
-/

open MeasureTheory Finset
open scoped ENNReal Classical

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
variable {p : ℕ → Ω → ℝ} {F : ℕ → MeasurableSpace Ω}

structure Posterior (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (A : Set Ω) (p : ℕ → Ω → ℝ) : Prop where
  nested : Monotone F
  ambient : ∀ n, F n ≤ mΩ
  obs : ∀ n, Measurable[F n] (p n)
  integrable : ∀ n, Integrable (p n) μ
  initial : ∀ z, 0 ≤ p 0 z
  law : ∀ n (s : Set Ω), MeasurableSet[F n] s →
    μ.real (A ∩ s) = ∫ z in s, p n z ∂μ

def dropAt (p : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) : Set Ω :=
  {z | p n z < r*p 0 z}

def firstDrop (p : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) : Set Ω :=
  dropAt p r n \ ⋃ k ∈ range n, dropAt p r k

lemma Posterior.observable (h : Posterior μ F A p) (r : ℝ) (n : ℕ) :
    MeasurableSet[F n] (firstDrop p r n) := by
  have hd (i) (hi : i ≤ n) : MeasurableSet[F n] (dropAt p r i) := by
    have hf : Measurable[F n] (p i) := (h.obs i).mono (h.nested hi) le_rfl
    have h0 : Measurable[F n] (p 0) := (h.obs 0).mono (h.nested (Nat.zero_le _)) le_rfl
    exact measurableSet_lt hf (measurable_const.mul h0)
  exact (hd n le_rfl).diff (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun hi => hd i (mem_range.mp hi).le)

omit mΩ in
lemma firstDrop_disjoint (p : ℕ → Ω → ℝ) (r : ℝ) (s : Finset ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint (firstDrop p r) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr h,hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr h,hj.1⟩⟩)

lemma Posterior.first_sum (h : Posterior μ F A p) {r : ℝ} (hr : 0 ≤ r)
    (s : Finset ℕ) :
    ∑ n ∈ s, μ.real (A ∩ firstDrop p r n) ≤ r * μ.real A := by
  have hm (n) : MeasurableSet (firstDrop p r n) :=
    h.ambient n _ (h.observable r n)
  have hf : μ.real A = ∫ z, p 0 z ∂μ := by
    simpa using h.law 0 Set.univ MeasurableSet.univ
  calc
    _ ≤ ∑ n ∈ s, r * ∫ z in firstDrop p r n, p 0 z ∂μ := by
      apply sum_le_sum
      intro n _
      rw [h.law n _ (h.observable r n),← integral_const_mul]
      exact setIntegral_mono_on (h.integrable n).integrableOn
        ((h.integrable 0).const_mul r).integrableOn (hm n) (fun _ hz => le_of_lt hz.1)
    _ = r * ∫ z in ⋃ n ∈ s, firstDrop p r n, p 0 z ∂μ := by
      rw [← mul_sum, integral_biUnion_finset s (fun n _ => hm n)
        (firstDrop_disjoint p r s) (fun _ _ => (h.integrable 0).integrableOn)]
    _ ≤ _ := by
      rw [hf]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (h.integrable 0) (ae_of_all _ h.initial)) hr

theorem Posterior.maximal [IsFiniteMeasure μ] (h : Posterior μ F A p)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real (A ∩ {z | ∃ n, p n z < r*p 0 z}) ≤ r * μ.real A := by
  have hs : A ∩ {z | ∃ n, p n z < r*p 0 z} ⊆ ⋃ n, A ∩ firstDrop p r n := by
    rintro z ⟨hz,hz'⟩
    have he : ∃ n, p n z < r*p 0 z := hz'
    refine Set.mem_iUnion.mpr ⟨Nat.find he,hz,Nat.find_spec he,?_⟩
    intro hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hi',hdrop⟩ := Set.mem_iUnion.mp hi
    exact Nat.find_min he (mem_range.mp hi') hdrop
  have hb : μ (⋃ n, A ∩ firstDrop p r n) ≤ ENNReal.ofReal (r * μ.real A) := by
    refine (measure_iUnion_le _).trans ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have hx := ENNReal.ofReal_le_ofReal (h.first_sum hr s)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hx
    have he (i : ℕ) : ENNReal.ofReal (μ.real (A ∩ firstDrop p r i)) =
        μ (A ∩ firstDrop p r i) := ofReal_measureReal (by finiteness)
    simpa only [he] using hx
  have hr' := mul_nonneg hr (show 0 ≤ μ.real A from measureReal_nonneg)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs).trans hb)
  rwa [ENNReal.toReal_ofReal hr'] at hle

/-- A child label is only relative to its own known spatial parent.
The set of labels may depend on the window. -/
structure PosteriorFamily (μ : Measure Ω) (A : ℕ → Set Ω) (p : ℕ → ℕ → Ω → ℝ)
    (F : ℕ → MeasurableSpace Ω) (s : Finset ℕ) : Prop where
  disjoint : (↑s : Set ℕ).PairwiseDisjoint A
  measurable : ∀ i ∈ s, MeasurableSet (A i)
  post : ∀ i ∈ s, Posterior μ F (A i) (p i)

theorem PosteriorFamily.maximal [IsProbabilityMeasure μ] {D : ℕ → Set Ω}
    {q : ℕ → ℕ → Ω → ℝ} {s : Finset ℕ} (h : PosteriorFamily μ D q F s)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real (⋃ i ∈ s, D i ∩ {z | ∃ n, q i n z < r*q i 0 z}) ≤ r := by
  refine (measureReal_biUnion_finset_le s _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, r * μ.real (D i) :=
      sum_le_sum fun i hi => (h.post i hi).maximal hr
    _ ≤ _ := by
      rw [← mul_sum, ← measureReal_biUnion_finset h.disjoint h.measurable]
      exact mul_le_of_le_one_right hr measureReal_le_one

end SliceWindows

import CutOverlaps.Positions

/-! Shift each term in the actual average of discarded and
ambiguous contributions to the same target. All equalities are
at the level of Lebesgue integrals of the stationary process. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} {s k : ℕ}

def moved (s i : ℕ) (U : Set (Path A)) :=
  shift (-((i:ℤ)*s)) ⁻¹' U

def rate (s k : ℕ) (D : Set (Path A)) (E : ℕ → Set (Path A)) (x : Path A) :=
  (∑ i ∈ Finset.range k, (bit (moved s i D) x + bit (moved s i (E i)) x)) / (k:ℝ)

theorem rate_bounds {D : Set (Path A)} {E : ℕ → Set (Path A)} (x : Path A) :
    0 ≤ rate s k D E x ∧ rate s k D E x ≤ 2 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      add_nonneg (bit_nonneg _ _) (bit_nonneg _ _)) (by positivity)
  by_cases h : k = 0
  · simp [rate,h]
  have a : 0 < (k:ℝ) := by positivity
  apply (div_le_iff₀ a).mpr
  calc
    _ ≤ ∑ _ ∈ Finset.range k, ((1:ℝ)+1) :=
      Finset.sum_le_sum fun _ _ => add_le_add (bit_le_one _ _) (bit_le_one _ _)
    _ = _ := by simp; ring

variable [MeasurableSpace A] (p : Process A) {D : Set (Path A)}
    {E : ℕ → Set (Path A)} {u : Path A → ℝ}

def charge (s k : ℕ) (D : Set (Path A)) (E : ℕ → Set (Path A)) (u : Path A → ℝ) :=
  (∑ i ∈ Finset.range k, ∫ x, (bit D x + bit (E i) x) *
    u (shift ((i:ℤ)*s) x) ∂p.law) / (k:ℝ)

theorem moved_measurable (s i : ℕ) (hD : MeasurableSet D) :
    MeasurableSet (moved s i D) := hD.preimage (measurable_shift _)

theorem bit_mul_integrable (hD : MeasurableSet D) (hu : Integrable u p.law) :
    Integrable (fun x => bit D x * u x) p.law := by
  have eq : (fun x => bit D x * u x) = D.indicator u := by
    funext x
    by_cases h : x ∈ D <;> simp [bit,h]
  rw [eq]
  exact hu.indicator hD

theorem rate_integrable (s : ℕ) (hD : MeasurableSet D) (hE : ∀ i < k, MeasurableSet (E i)) :
    Integrable (rate s k D E) p.law :=
  (integrable_finset_sum (Finset.range k) fun i hi =>
    (bit_integrable p.law (moved_measurable s i hD)).add
      (bit_integrable p.law (moved_measurable s i (hE i (Finset.mem_range.mp hi))))).div_const _

theorem item_integrable (s i : ℕ) {B : Set (Path A)}
    (hD : MeasurableSet D) (hB : MeasurableSet B) (hu : Integrable u p.law) :
    Integrable (fun x => (bit (moved s i D) x + bit (moved s i B) x) * u x) p.law := by
  simp only [add_mul]
  exact (bit_mul_integrable p (moved_measurable _ _ hD) hu).add
    (bit_mul_integrable p (moved_measurable _ _ hB) hu)

theorem cost_integrable (s : ℕ) (hD : MeasurableSet D)
    (hE : ∀ i < k, MeasurableSet (E i)) (hu : Integrable u p.law) :
    Integrable (fun x => rate s k D E x * u x) p.law := by
  simp only [rate,div_mul_eq_mul_div,Finset.sum_mul]
  exact (integrable_finset_sum (Finset.range k) fun i hi =>
    item_integrable p s i hD (hE i (Finset.mem_range.mp hi)) hu).div_const _

theorem centered_item (s i : ℕ) {B : Set (Path A)}
    (hD : MeasurableSet D) (hB : MeasurableSet B) (hu : Integrable u p.law) :
    (∫ x, (bit D x + bit B x) * u (shift ((i:ℤ)*s) x) ∂p.law) =
      ∫ x, (bit (moved s i D) x + bit (moved s i B) x) * u x ∂p.law := by
  rw [←mean_preserved (shift_preserving p ((i:ℤ)*s)) (item_integrable p s i hD hB hu)]
  have z : ∀ x : Path A, shift (0:ℤ) x = x := by
    intro x
    funext j
    simp [shift]
  simp only [moved,bit_preimage,shift_twice,add_neg_cancel,z]

theorem centered (s : ℕ) (hD : MeasurableSet D) (hE : ∀ i < k, MeasurableSet (E i))
    (hu : Integrable u p.law) :
    charge p s k D E u = ∫ x, rate s k D E x * u x ∂p.law := by
  simp only [charge,rate,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finset_sum (Finset.range k) (fun i hi =>
    item_integrable p s i hD (hE i (Finset.mem_range.mp hi)) hu)]
  exact congrArg (· / (k:ℝ)) (Finset.sum_congr rfl
    fun i hi => centered_item p s i hD (hE i (Finset.mem_range.mp hi)) hu)

theorem rate_mean (s : ℕ) (hD : MeasurableSet D) (hE : ∀ i < k, MeasurableSet (E i))
    {d : ℝ} (hd : 0 ≤ d) (bound : ∀ i < k, p.law.real D + p.law.real (E i) ≤ d) :
    (∫ x, rate s k D E x ∂p.law) ≤ d := by
  by_cases h : k = 0
  · simpa only [h,rate,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,div_zero,
      integral_zero] using hd
  have a : 0 < (k:ℝ) := by positivity
  unfold rate
  rw [integral_div,integral_finset_sum (Finset.range k)
    (f := fun i x => bit (moved s i D) x + bit (moved s i (E i)) x) (fun i hi =>
    (bit_integrable p.law (moved_measurable s i hD)).add
      (bit_integrable p.law (moved_measurable s i (hE i (Finset.mem_range.mp hi)))))]
  apply (div_le_iff₀ a).mpr
  calc
    _ ≤ ∑ _ ∈ Finset.range k, d := by
      refine Finset.sum_le_sum fun i hi => ?_
      have e := hE i (Finset.mem_range.mp hi)
      have u := moved_measurable s i hD
      have v := moved_measurable s i e
      rw [integral_add (bit_integrable p.law u) (bit_integrable p.law v),
        bit_mean _ u,bit_mean _ v,moved,moved,p.shift_measure hD,p.shift_measure e]
      exact bound i (Finset.mem_range.mp hi)
    _ = _ := by simp [mul_comm]

end CutOverlaps

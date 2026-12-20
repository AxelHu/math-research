import SpectralSampling.Frequencies

/-!
# Raw lists for the infimum over eigenfunction approximations

Only entries with index below m are used at precision m. Lists need
not be normalized, nonzero, injective in phase, or nested over m.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

structure RawList (μ : Measure ℝ) where
  angle : ℕ → ℝ
  entry : ℕ → ℝ → ℂ
  square : ∀ i, Square μ (entry i)
  eigen : ∀ i, eigenAt μ (angle i) (entry i)

variable {μ : Measure ℝ}

theorem square_zero (μ : Measure ℝ) : Square μ (fun _ => 0) :=
  ⟨measurable_const, by simp⟩

instance (μ : Measure ℝ) : Nonempty (RawList μ) :=
  ⟨⟨fun _ => 0,fun _ _ => 0,fun _ => square_zero μ,
    fun _ => Eventually.of_forall (fun _ => (mul_zero _).symm)⟩⟩

namespace RawList

variable (a : RawList μ)

def partialValue (m : ℕ) (x : ℝ) := ∑ i ∈ Finset.range m, a.entry i x

def error (m : ℕ) := ∫ x, ‖a.partialValue m x - unitPhase x‖^2 ∂μ

theorem error_nonneg (m : ℕ) : 0 ≤ a.error m :=
  integral_nonneg (fun _ => sq_nonneg _)

def truncate (m : ℕ) : RawList μ where
  angle := a.angle
  entry i := if i < m then a.entry i else fun _ => 0
  square i := by split; exact a.square i; exact square_zero μ
  eigen i := by
    split
    · exact a.eigen i
    · exact Eventually.of_forall (fun _ => (mul_zero _).symm)

theorem truncate_error {m n : ℕ} (hm : m ≤ n) :
    (a.truncate m).error n = a.error m := by
  have he (x : ℝ) : (a.truncate m).partialValue n x = a.partialValue m x := by
    unfold partialValue
    rw [← Finset.sum_subset (Finset.range_mono hm) (f := fun i => (a.truncate m).entry i x)
      (fun i _ hn => by simp [truncate,show ¬ i < m by simpa using hn])]
    exact Finset.sum_congr rfl (fun i hi => by simp [truncate,Finset.mem_range.mp hi])
  simp only [error,he]

def group (m i : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range m with firstIndex a.angle j = i, a.entry j x

theorem group_square (m i : ℕ) : Square μ (a.group m i) := by
  let u := fun j => if firstIndex a.angle j = i then a.entry j else fun _ => 0
  have he : a.group m i = fun x => ∑ j ∈ Finset.range m, u j x := by
    ext x
    simp only [group,u,Finset.sum_filter,ite_apply]
  rw [he]
  apply Square.sum
  intro j
  unfold u
  split
  · exact a.square j
  · exact square_zero μ

theorem group_eigen (m N i : ℕ) :
    eigenAt μ (fill a.angle m N i) (a.group m i) := by
  have he : ∀ᵐ x ∂μ, ∀ j, a.entry j (twice x) = unitPhase (a.angle j) * a.entry j x :=
    ae_all_iff.mpr a.eigen
  filter_upwards [he] with x hx
  unfold group
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hj
  rw [hx, ← hi, fill_at_first a.angle N (Finset.mem_range.mp hm)]

theorem group_sum (m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range m, a.group m i x = a.partialValue m x :=
  Finset.sum_fiberwise_of_maps_to (fun i hi =>
    Finset.mem_range.mpr (lt_of_le_of_lt (first_le a.angle i) (Finset.mem_range.mp hi)))
    (fun j => a.entry j x)

/-- Every raw list has a packet with distinct phases and identical error. -/
theorem packet (h : MeasurePreserving twice μ μ) (m : ℕ) :
    ∃ s : Waves μ, s.err unitPhase m = a.error m := by
  obtain ⟨N,hN⟩ := fresh_phases a.angle m
  let s : Waves μ := ⟨h, fill a.angle m N, fill_injective a.angle hN,
    a.group m, a.group_square m, a.group_eigen m N⟩
  refine ⟨s,?_⟩
  have he : s.sectionSum m = a.partialValue m := funext (a.group_sum m)
  simp only [Waves.err, error, he]

end RawList
end
end SpectralSampling

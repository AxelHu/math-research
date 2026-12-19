import JointCap.GridSmallData

/-! The equal-time reverse estimate applied to the actual image
partition, using only occupied cells at every order including zero. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {B : Type*} {m : B → ℝ} {q v T t : ℝ}

theorem FiniteHistogram.entropy_of_reverse (h : FiniteHistogram m) (hq : q < 1)
    (hb : 1 ≤ (∑ z ∈ occupiedLabels m, m z ^ q) * exp ((1 - q) * (v * (T - t)))) :
    v * t - v * T ≤ lawRenyi m q := by
  have hl := log_le_log zero_lt_one hb
  rw [log_one, log_mul (h.power_pos q).ne' (exp_pos _).ne', log_exp] at hl
  rw [lawRenyi, if_neg hq.ne, le_div_iff₀ (sub_pos.mpr hq)]
  linarith only [hl]

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} {X : Set V} {K : Set (V →L[ℝ] Y)}
  {P : V →L[ℝ] Y} {F : V → Y} {δ : ℝ}

/-- Use the singleton family to retain the common reference exactly. -/
theorem grid_part (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hF : Near X P F δ)
    (t : ℝ) (z : Fin (Module.finrank ℝ Y) → ℤ) :
    ∃ A : Part X P δ, A.piece = gridPiece X F t z ∧ A.time = t := by
  obtain ⟨⟨Q, hQ, A⟩, ha, ht⟩ := grid_assignment hX.measurableSet hμ (Set.mem_singleton P) hF t z
  change Q = P at hQ
  subst Q
  exact ⟨A, ha, ht⟩

variable [IsProbabilityMeasure μ]

theorem SmallPartitions.grid_power (h : SmallPartitions μ K X δ q v T)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hP : P ∈ K) (hF : Near X P F δ)
    (t : ℝ) :
    let m := cellProbability (μ.map F) (imageGrid Y t)
    1 ≤ (∑ z ∈ occupiedLabels m, m z ^ q) * exp ((1 - q) * (v * (T - t))) := by
  let m := cellProbability (μ.map F) (imageGrid Y t)
  let s := occupiedLabels m
  have hm := image_histogram hX hμ hF.cont t
  choose A ha using grid_part hX hμ hF t
  have hd : Set.PairwiseDisjoint (↑s) (fun z => (A z).piece) := by
    intro z _ w _ hne
    change Disjoint (A z).piece (A w).piece
    rw [(ha z).1, (ha w).1]
    exact Set.disjoint_left.mpr fun _ hz hw => hne (Eq.trans (Eq.symm hz.2) hw.2)
  have he (z) : μ.real (A z).piece = m z := by
    rw [(ha z).1]
    exact (gridPiece_measure hX.measurableSet hμ hF.cont t z).2
  have ht : ∑ z ∈ s, μ.real (A z).piece = 1 :=
    (Finset.sum_congr rfl fun z _ => he z).trans hm.total
  have hs : ∑ z ∈ s, positivePower q (μ.real (A z).piece) = ∑ z ∈ s, m z ^ q := by
    apply Finset.sum_congr rfl
    intro z hz
    have hp : 0 < m z := (hm.mem z).mp hz
    rw [he z, positivePower, if_neg hp.ne']
  have hb := h P hP _ s A t hd ht (fun z _ => (ha z).2)
  rw [hs] at hb
  exact hb

theorem SmallPartitions.entropy_floor (h : SmallPartitions μ K X δ q v T)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : q < 1) :
    UniformEntropyFloor μ K X δ q v (v * T) := by
  intro P hP F hF t
  exact (image_histogram hX hμ hF.cont t).entropy_of_reverse hq (h.grid_power hX hμ hP hF t)

end JointCap

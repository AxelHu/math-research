import SparseReturns.Witness

/-!
# Integrating the adaptive square test

Stationarity is formulated on real representatives, as in FibreEntropy.
The choice of an arithmetic witness need not be measurable.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {M L i j P : ℕ} {μ : Measure ℝ}

theorem cell_periodic (L k : ℕ) (x : ℝ) :
    cell L ((k:ℝ)*Int.fract x) = cell L ((k:ℝ)*x) := by
  apply cell_eq.mpr
  have h : Int.fract ((k:ℝ)*Int.fract x) = Int.fract ((k:ℝ)*x) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-((k:ℤ)*⌊x⌋), ?_⟩
    unfold Int.fract
    push_cast
    ring
  unfold digit
  rw [h]

theorem scaled_obs (L k : ℕ) : Observation (fun x : ℝ => cell L ((k:ℝ)*x)) :=
  fun a => ((cell_obs L) a).preimage (measurable_const.mul measurable_id)

theorem mass_scale (h : Invariant μ P) (k : ℕ) (a : Fin (L+1)) :
    mass μ (fun x => cell L (((k*P:ℕ):ℝ)*x)) a
      = mass μ (fun x => cell L ((k:ℝ)*x)) a := by
  let s : Set ℝ := {x | cell L ((k:ℝ)*x) = a}
  have hs : MeasurableSet s := scaled_obs L k a
  have h₁ : Measurable (fun x : ℝ => Int.fract ((P:ℝ)*x)) :=
    (measurable_const.mul measurable_id).fract
  have h₂ : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  have he := congrArg (fun ν : Measure ℝ => ν s) h
  dsimp only at he
  rw [Measure.map_apply h₁ hs, Measure.map_apply h₂ hs] at he
  simp only [s, Set.preimage_setOf_eq, cell_periodic] at he
  unfold mass Measure.real
  simp only [Nat.cast_mul, mul_assoc]
  exact congrArg ENNReal.toReal he

theorem square_mass (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (t : Square M) (a : Fin (L+1)) :
    mass μ (fun x => letters M L x t) a = mass μ (cell L) a := by
  suffices hu : ∀ i j : ℕ,
      mass μ (fun x => cell L (((2^i*3^j:ℕ):ℝ)*x)) a = mass μ (cell L) a from
    hu t.1.val t.2.val
  intro i j
  induction j with
  | zero =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (2:ℕ), pow_zero, mul_one, mass_scale h₂]
      simpa using ih
  | succ j ih =>
    rw [pow_succ (3:ℕ), ← mul_assoc, mass_scale h₃]
    exact ih

/-- No union bound over witnesses is required. -/
theorem square_event [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    {s : Set ℝ} (hs : MeasurableSet s) {B : ℝ}
    (h : ∀ x ∈ s, Rich (letters (2*M) L x) ((M:ℝ)^2 * B))
    (hM : 0 < M) : μ.real s * B ≤ 4 * gridEntropy μ L := by
  have ht := rich_event (cell_obs L)
    (b := fun t : Square (2*M) => fun x => letters (2*M) L x t)
    (fun t => scaled_obs L (scale t)) (square_mass h₂ h₃) hs h
  simp only [Square, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)^2 by positivity)
  unfold gridEntropy
  nlinarith

end
end SparseReturns

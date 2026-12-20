import FibreEntropy.Energy

/-!
# Entropy of a digit given the exact tail

Conditional entropy given a standard Borel variable is taken in its
finite-partition definition, the infimum over finite measurable observations
of that variable. No choice of regular conditional probabilities is used.
-/

open MeasureTheory Filter Real

namespace FibreEntropy
noncomputable section

theorem Observation.pair {Ω α β : Type*} [MeasurableSpace Ω] {f : Ω → α} {g : Ω → β}
    (hf : Observation f) (hg : Observation g) : Observation (fun x => (f x, g x)) := by
  rintro ⟨i,j⟩
  change MeasurableSet {x | (f x,g x) = (i,j)}
  simpa [Prod.mk.injEq, Set.setOf_and] using (hf i).inter (hg j)

theorem entropy_refine {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → α} {g : Ω → β} (hf : Observation f) (hg : Observation g)
    (h : ∀ x y, f x = f y → g x = g y) : entropy μ g ≤ entropy μ f := by
  rw [hf.entropy_eq μ, hg.entropy_eq μ]
  refine integral_mono_ae (hg.integrable μ (fun b => -log (mass μ g b)))
    (hf.integrable μ (fun i => -log (mass μ f i))) ?_
  filter_upwards [mass_positive_ae μ f] with x hx
  have hm : mass μ f (f x) ≤ mass μ g (g x) :=
    measureReal_mono (fun y hy => h y x hy)
  exact neg_le_neg (Real.log_le_log hx hm)

/-- An extra, unused label keeps the zero-resolution convention total. -/
def cell (d : ℕ) (x : ℝ) : Fin (d+1) :=
  ⟨(digit d x).toNat, by
    rcases Nat.eq_zero_or_pos d with h|h
    · simp [h, digit]
    · have he := digit_bounds h x
      omega⟩

theorem cell_eq {d : ℕ} {x y : ℝ} :
    cell d x = cell d y ↔ digit d x = digit d y := by
  rcases Nat.eq_zero_or_pos d with h|h
  · simp [h, digit, cell]
  · have hx := digit_bounds h x
    have hy := digit_bounds h y
    rw [Fin.ext_iff]
    simp only [cell]
    omega

theorem cell_obs (d : ℕ) : Observation (cell d) := by
  have he : Measurable (digit d) := (measurable_const.mul measurable_id.fract).floor
  intro i
  have ht : Measurable (fun x => (digit d x).toNat) :=
    (measurable_of_countable Int.toNat).comp he
  have h := measurableSet_eq_fun ht (measurable_const (a := i.val))
  simpa only [cell, Fin.ext_iff] using h

def tail (d : ℕ) (x : ℝ) : ℝ := Int.fract ((d : ℝ)*x)

theorem observation_tail {α : Type*} {f : ℝ → α} (hf : Observation f) (d : ℕ) :
    Observation (fun x => f (tail d x)) := by
  have ht : Measurable (tail d) := (measurable_const.mul measurable_id).fract
  exact fun i => (hf i).preimage ht

theorem digit_tail (d M : ℕ) (x : ℝ) :
    digit M (tail d x) = digit M ((d : ℝ)*x) := by
  simp [digit, tail]

def gridEntropy (μ : Measure ℝ) (d : ℕ) : ℝ := entropy μ (cell d)
def tailEntropy (μ : Measure ℝ) (d M : ℕ) : ℝ := entropy μ (fun x => cell M (tail d x))

def refinements (μ : Measure ℝ) (d : ℕ) : Set ℝ :=
  {r | ∃ n : ℕ, ∃ f : ℝ → Fin n, Observation f ∧
    r = entropy μ (fun x => (cell d x, f (tail d x))) - entropy μ (fun x => f (tail d x))}

def fibreEntropy (μ : Measure ℝ) (d : ℕ) : ℝ := sInf (refinements μ d)

theorem fibre_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {f : ℝ → Fin n}
    (hf : Observation f) (d : ℕ) :
    fibreEntropy μ d ≤ entropy μ (fun x => (cell d x, f (tail d x))) -
      entropy μ (fun x => f (tail d x)) := by
  have hb : BddBelow (refinements μ d) := by
    refine ⟨0, ?_⟩
    rintro r ⟨k,g,hg,rfl⟩
    have h := observation_tail hg d
    exact sub_nonneg.mpr
      (entropy_refine μ ((cell_obs d).pair h) h (fun _ _ he => congrArg Prod.snd he))
  exact csInf_le hb ⟨n,f,hf,rfl⟩

end
end FibreEntropy

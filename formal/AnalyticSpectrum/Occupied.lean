import AnalyticSpectrum.Overlap

/-! Passing to positive rows and occupied labels inside a finite table.
At order zero the sum counts precisely the positive cells. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J K : Type*} [Fintype I] {p : I → ℝ}

def positivePart (p : I → ℝ) (i : {i // 0 < p i}) : ℝ := p i

theorem sum_positive_rows (p f : I → ℝ) :
    ∑ i : {i // 0 < p i}, f i = ∑ i ∈ univ.filter (fun i => 0 < p i), f i := by
  symm
  exact sum_subtype _ (by intro i; simp) f

theorem sum_on_support (hp : IsLaw p) (f : I → ℝ) (hz : ∀ i, p i = 0 → f i = 0) :
    ∑ i : {i // 0 < p i}, f i = ∑ i, f i := by
  rw [sum_positive_rows]
  apply sum_filter_of_ne
  intro i _ hi
  exact lt_of_le_of_ne (hp.nonneg i) (fun he => hi (hz i he.symm))

theorem IsLaw.positivePart_law (hp : IsLaw p) : IsLaw (positivePart p) := by
  refine ⟨fun i => i.property.le, ?_⟩
  exact (sum_on_support hp p (fun _ he => he)).trans hp.total

theorem IsLaw.positive_nonempty (hp : IsLaw p) : Nonempty {i // 0 < p i} := by
  obtain ⟨i, hi⟩ := hp.exists_pos
  exact ⟨⟨i, hi⟩⟩

def occupiedEntropy (p : I → ℝ) (q : ℝ) : ℝ :=
  if q = 1 then Shannon p else
    log (∑ i ∈ univ.filter (fun i => 0 < p i), p i ^ q) / (1 - q)

theorem occupied_zero (p : I → ℝ) :
    occupiedEntropy p 0 = log ((univ.filter fun i => 0 < p i).card : ℝ) := by
  simp [occupiedEntropy]

theorem grid_on_support (hp : IsLaw p) (q : ℝ) :
    gridEntropy (positivePart p) q = occupiedEntropy p q := by
  by_cases he : q = 1
  · simp only [gridEntropy, occupiedEntropy, if_pos he, Shannon]
    exact congrArg Neg.neg (sum_on_support hp (fun i => p i * log (p i))
      (fun i hi => by simp [hi]))
  · simp only [gridEntropy, occupiedEntropy, if_neg he, renyi, powerSum, positivePart]
    rw [sum_positive_rows p (fun i => p i ^ q)]

variable [DecidableEq J] [DecidableEq K]

def supportLabel (hp : IsLaw p) (g : I → J) (i : {i // 0 < p i}) :
    {j // 0 < cell g p j} :=
  ⟨g i, i.property.trans_le (le_own_cell g hp.nonneg i)⟩

theorem cell_on_support (hp : IsLaw p) (g : I → J) :
    cell (supportLabel hp g) (positivePart p) = positivePart (cell g p) := by
  funext j
  let f (i : I) := if g i = j.val then p i else 0
  calc
    _ = ∑ i : {i // 0 < p i}, f i := by
      rw [cell, sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [Subtype.ext_iff, supportLabel, positivePart, f]
    _ = ∑ i, f i := sum_on_support hp f (fun i hi => by simp [f, hi])
    _ = _ := by
      change _ = ∑ i ∈ univ.filter (fun i => g i = j.val), p i
      rw [sum_filter]

def activeNeighbors (p : I → ℝ) (h : I → K) (g : I → J) (k : K) : Finset J :=
  (univ.filter (fun i => 0 < p i ∧ h i = k)).image g

theorem support_neighbors (hp : IsLaw p) (h : I → K) (g : I → J)
    (k : {k // 0 < cell h p k}) :
    (neighbors (supportLabel hp h) (supportLabel hp g) k).card ≤
      (activeNeighbors p h g k).card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have he : h i.val = k.val := congrArg Subtype.val (mem_filter.mp hi).2
  exact mem_image.mpr ⟨i.val, mem_filter.mpr ⟨mem_univ _, i.property, he⟩, rfl⟩

/-- Both alphabets may contain unused labels. Only nonzero rows of the joint
law count towards incidence, and the endpoint q = 0 counts occupied cells. -/
theorem occupied_overlap [Fintype J] [Fintype K] (hp : IsLaw p)
    {g : I → J} {h : I → K} {M : ℕ} {q : ℝ}
    (hm : ∀ k, (activeNeighbors p h g k).card ≤ M)
    (hm' : ∀ j, (activeNeighbors p g h j).card ≤ M)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |occupiedEntropy (cell g p) q - occupiedEntropy (cell h p) q| ≤ log M := by
  letI := (hp.cells g).positive_nonempty
  letI := (hp.cells h).positive_nonempty
  rw [← grid_on_support (hp.cells g), ← grid_on_support (hp.cells h),
    ← cell_on_support hp g, ← cell_on_support hp h]
  refine grid_overlap (fun i => i.property) hp.positivePart_law.total ?_ ?_
    (fun k => (support_neighbors hp h g k).trans (hm k))
    (fun j => (support_neighbors hp g h j).trans (hm' j)) hq hq'
  · rw [cell_on_support]
    exact fun j => j.property
  · rw [cell_on_support]
    exact fun k => k.property

end AnalyticSpectrum

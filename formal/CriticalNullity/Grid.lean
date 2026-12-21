import CriticalNullity.Columns

/-! A bound for each transverse column implies a single exponential moment
estimate for the full grid. The exponent is independent of the depth. -/

open Finset

namespace CriticalNullity

variable {ι : Type*} [Fintype ι]

/-- The cell labels are the cubes in all coordinates and the column labels
are the transverse cubes at the last level. In dimension split q + d with
p = q - s, take a i = 2^((p+d)i) and b i = 2^(pi+dN). -/
structure Grid (ι : Type*) [Fintype ι] (N : ℕ) (K : ℝ) where
  weight : ι → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  cell : ℕ → ι → ℕ
  refines : ∀ {i j x y}, i ≤ j → j < N → cell j x = cell j y → cell i x = cell i y
  last : ι → ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  ha : ∀ i, i < N → 0 ≤ a i
  hb : ∀ i, i < N → 0 ≤ b i
  count : ∀ i, i < N → ∀ k,
    a i * (((univ.filter fun x => cell i x = k).image last).card : ℝ) ≤ b i
  potential : ∀ x, ∑ i ∈ range N,
    b i * mass weight (fibre (fibre univ (cell i) x) last x) ≤ K

namespace Grid

variable {N : ℕ} {K : ℝ} (G : Grid ι N K)

lemma restricted (j k : ℕ) :
    ∑ x : ι with G.cell j x = k, G.weight x *
      (∑ i ∈ Ico j N, G.a i * mass G.weight (fibre univ (G.cell i) x))
        ≤ K * ∑ x : ι with G.cell j x = k, G.weight x := by
  let s := univ.filter fun x => G.cell j x = k
  have same (x : ι) (hx : x ∈ s) (i : ℕ) (hi : i ∈ Ico j N) :
      fibre s (G.cell i) x = fibre univ (G.cell i) x := by
    ext y
    simp only [fibre, s, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => (G.refines (mem_Ico.mp hi).1
      (mem_Ico.mp hi).2 h).trans (mem_filter.mp hx).2
  have cnt (i : ℕ) (hi : i ∈ Ico j N) (l : ℕ) :
      G.a i * (((s.filter fun x => G.cell i x = l).image G.last).card : ℝ) ≤
        G.b i := by
    have sub : (s.filter fun x => G.cell i x = l).image G.last ⊆
        (univ.filter fun x => G.cell i x = l).image G.last :=
      image_subset_image (filter_subset_filter _ (subset_univ _))
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card sub)) (G.ha i (mem_Ico.mp hi).2)).trans
        (G.count i (mem_Ico.mp hi).2 l)
  have pot (x : ι) (hx : x ∈ s) :
      ∑ i ∈ Ico j N, G.b i *
        mass G.weight (fibre (fibre s (G.cell i) x) G.last x) ≤ K := by
    apply le_trans _ (G.potential x)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show Ico j N ⊆ range N from fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i hi _ => mul_nonneg (G.hb i (mem_range.mp hi)) (mass_nonneg G.nonneg _)))
    exact le_of_eq (sum_congr rfl fun i hi => by rw [same x hx i hi])
  refine le_trans ?_ (column_energy G.nonneg s (Ico j N) G.cell G.last G.a G.b K
    (fun i hi => G.ha i (mem_Ico.mp hi).2) cnt pot)
  apply le_of_eq
  exact sum_congr rfl fun x hx => congrArg (G.weight x * ·)
    (sum_congr rfl fun i hi => by rw [same x hx i hi])

def row : Row ι N K where
  weight := G.weight
  nonneg := G.nonneg
  cell := G.cell
  refines := G.refines
  cost := fun i x => G.a i * mass G.weight (fibre univ (G.cell i) x)
  pos := fun j hj _ => mul_nonneg (G.ha j hj) (mass_nonneg G.nonneg _)
  adapted := by
    intro j x y _ h
    simp only [fibre, h]
  budget := fun j _ => G.restricted j

/-- The estimate for the first N levels of any such grid. -/
theorem exponential (hK : 0 ≤ K) (c : ℝ) (hc : 0 ≤ c) :
    (1 - c * K) * (∑ x, G.weight x * Real.exp (c *
      ∑ i ∈ range N, G.a i * mass G.weight (fibre univ (G.cell i) x))) ≤
      ∑ x, G.weight x :=
  G.row.exponential hK c hc

end Grid

end CriticalNullity

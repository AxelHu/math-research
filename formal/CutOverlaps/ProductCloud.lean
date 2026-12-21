import CutOverlaps.IntervalDimension

/-! A loss in the entropy rate forces exponentially many
distinct exact products in one report, at every sufficiently
large length. The count uses the exact maps. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Products
open Components Angles Cells TestGeometry

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Nonempty A] [Fintype A]

def Cloud (g : A → 𝕜 → 𝕜) (I : Set 𝕜) (n : ℕ) (t δ : ℝ) :=
  ∃ U : Finset (I → 𝕜), (2:ℝ)^t < U.card ∧
    (∀ F ∈ U, ∃ w : Word A n, ∀ z : I, F z = product g w z) ∧
    ∀ F ∈ U, ∀ G ∈ U, ∀ z : I, dist (F z) (G z) ≤ δ

def Crowding (g : A → 𝕜 → 𝕜) (I : Set 𝕜) :=
  ∃ t : ℝ, 0 < t ∧ ∀ a : ℝ, 0 < a →
    ∀ᶠ n : ℕ in atTop, Cloud g I n (t*n) (tolerance ((2:ℝ)^(a*n)))

variable [MeasurableSpace A] (g : A → 𝕜 → 𝕜) (I : Set 𝕜)
    (n : ℕ) (P : Cells (Path A))

def entry (w : Word A n) : I → 𝕜 := fun z => product g w z

def row (x : Path A) : Finset (I → 𝕜) :=
  (finite_range (entry g I n)).toFinset.filter fun F =>
    ∃ y ∈ P.atPoint x, entry g I n (block 0 n y) = F

omit [NontriviallyNormedField 𝕜] in
theorem row_mem {x y : Path A} (hy : y ∈ P.atPoint x) :
    entry g I n (block 0 n y) ∈ row g I n P x :=
  Finset.mem_filter.mpr ⟨(finite_range _).mem_toFinset.mpr (mem_range_self _),y,hy,rfl⟩

omit [NontriviallyNormedField 𝕜] [Fintype A] [MeasurableSpace A] in
theorem read_entry (x : Path A) (z : I) :
    entry g I n (block 0 n x) z = composeMaps g n x z := by
  rw [entry,read_product]

variable [MeasurableSingletonClass A]

omit [NontriviallyNormedField 𝕜] in
theorem small_rows {k : ℕ} (small : ∀ x, (row g I n P x).card ≤ k) :
    Lists (originalLabel g I n) P k := by
  intro x
  let atoms : (I → 𝕜) → Set (Path A) :=
    fun F => {w | entry g I n (block 0 n w) = F}
  refine ⟨(row g I n P x).image atoms,Finset.card_image_le.trans (small x),?_⟩
  intro y hy
  exact Finset.mem_image.mpr ⟨_,row_mem g I n P hy,rfl⟩

omit [NontriviallyNormedField 𝕜] in
theorem many_products (p : Process A) {t : ℝ} (nn : 0 ≤ t)
    (high : entropyOf p P + t < entropyOf p (originalLabel g I n)) :
    ∃ x, (2:ℝ)^t < (row g I n P x).card := by
  by_contra! few
  let k := ⌊(2:ℝ)^t⌋₊
  have big : 1 ≤ (2:ℝ)^t := Real.one_le_rpow (by norm_num) nn
  have pos : 0 < k := Nat.floor_pos.mpr big
  have lists := small_rows g I n P (k := k) (fun x => Nat.le_floor (few x))
  have price := lists.price p.law pos MeasurableSet.univ
  rw [probReal_univ,one_mul] at price
  have bound : bits (1/(k:ℝ)) ≤ t := by
    apply le_trans _ (bits_tolerance t).le
    apply bits_mono (tolerance_pos t)
    rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),one_div]
    exact (inv_anti₀ (by positivity) (Nat.floor_le (by positivity)))
  have swap := swap_cost p P (originalLabel g I n)
  have nonneg := entropy_nonneg p.law MeasurableSet.univ P (originalLabel g I n)
  linarith only [high,price,bound,swap,nonneg]

end CutOverlaps.Products

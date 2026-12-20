import FiniteHeightDeficit.Square

/-!
The measurable pair estimate with finite height sets. U and V denote
the two height functions already raised to beta. W is the largest
contribution of the other labels when those coordinates are held fixed.
-/

noncomputable section
namespace FiniteHeightDeficit
open Finset MeasureTheory

def ratios (A B : Finset ℝ) :=
  ((A ×ˢ B).image fun z => z.1 / z.2).filter fun r => 0 < r

theorem ratio_count (A B : Finset ℝ) : (ratios A B).card ≤ A.card * B.card := by
  refine ((card_filter_le _ _).trans card_image_le).trans_eq ?_
  exact card_product A B

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U V W : Ω → ℝ} {p s : ℝ}

theorem column_loss (hp : 1 < p) (hs : 0 ≤ s)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (A B : Finset ℝ) (hA : ∀ w, 0 < U w → U w ∈ A)
    (hB : ∀ w, 0 < V w → V w ∈ B)
    (hdom : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      support μ U V W x y ≤ normAt p s x y) :
    uniformSize p s / (512 * (1 + (A.card:ℝ)*B.card)^2) ≤
      area (deficit p s μ U V W) 1 2 1 2 := by
  have hS (r : ℝ) (h : r ∈ ratios A B) : 0 < r := (mem_filter.mp h).2
  have hcov (w : Ω) (ha : 0 < U w) (hb : 0 < V w) : U w/V w ∈ ratios A B :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(U w,V w),mem_product.mpr ⟨hA w ha,hB w hb⟩,rfl⟩,
      div_pos ha hb⟩
  have hn := ratio_count A B
  have hh := square_lower hp hs hu hv hw hu0 hv0 hS hcov
    (n := 4*(1+A.card*B.card)) (by omega) (by omega) hdom
  push_cast at hh
  convert hh using 2
  ring

theorem column_loss_positive (hp : 1 < p) (hs : 0 ≤ s)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (A B : Finset ℝ) (hA : ∀ w, 0 < U w → U w ∈ A)
    (hB : ∀ w, 0 < V w → V w ∈ B)
    (hdom : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      support μ U V W x y ≤ normAt p s x y) :
    0 < area (deficit p s μ U V W) 1 2 1 2 := by
  refine lt_of_lt_of_le ?_ (column_loss hp hs hu hv hw hu0 hv0 A B hA hB hdom)
  have := sub_pos.mpr hp
  unfold uniformSize
  positivity

end FiniteHeightDeficit

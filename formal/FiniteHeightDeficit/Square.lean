import FiniteHeightDeficit.Tiles

/-!
The full quantitative square estimate. Integrals use ordinary
Lebesgue measure on each coordinate. The remaining p-th powers
enter only through their nonnegative sum s.
-/

noncomputable section
namespace FiniteHeightDeficit
open Finset MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U V W : Ω → ℝ} {p s : ℝ} {n : ℕ} {S : Finset ℝ}

theorem square_lower (hp : 1 < p) (hs : 0 ≤ s)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (hS : ∀ r ∈ S, 0 < r) (hcover : ∀ w, 0 < U w → 0 < V w → U w/V w ∈ S)
    (hn : 4*S.card ≤ n) (hn0 : 0 < n)
    (hdom : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      support μ U V W x y ≤ normAt p s x y) :
    uniformSize p s / (32 * (n : ℝ)^2) ≤ area (deficit p s μ U V W) 1 2 1 2 := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn0
  let X := fun i : ℕ => 1 + (i : ℝ)/n
  let h := 1/(2 * (n : ℝ))
  let G := deficit p s μ U V W
  have hh : 0 < h := by unfold h; positivity
  have hX : Monotone X := fun i j hij => by
    unfold X
    exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast hij) hnr.le) 1
  have hz : X 0 = 1 := by simp [X]
  have he : X n = 2 := by simp [X,div_self hnr.ne']; norm_num
  have hstep (i : ℕ) : X (i+1) = X i+2*h := by
    simp only [X,h,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have hc : Continuous (Function.uncurry G) := deficit_continuous hp s hu hv hw
  have hnon : ∀ x ∈ Set.Icc (X 0) (X n), ∀ y ∈ Set.Icc (X 0) (X n), 0 ≤ G x y := by
    rw [hz,he]
    exact fun x hx y hy => sub_nonneg.mpr (hdom x hx y hy)
  obtain ⟨hcount,hrect⟩ := many_rectangles hp hs hu hv hw hu0 hv0 hS hcover hn hX
    (fun i => by dsimp [X]; positivity) hz.ge he.le hdom
  have ht (z : ℕ × ℕ) (hmem : z ∈ clear X n S) :
      uniformSize p s * h^4 ≤ tile G X z := by
    rcases z with ⟨i,j⟩
    have hg := (mem_sdiff.mp hmem).1
    simp only [grid,mem_product,mem_range] at hg
    have hi := hX (show i+1 ≤ n from hg.1)
    have hj := hX (show j+1 ≤ n from hg.2)
    rw [hstep] at hi hj
    change uniformSize p s * h^4 ≤ area G (X i) (X (i+1)) (X j) (X (j+1))
    rw [hstep,hstep]
    apply cell_area hh hc
    · exact fun x hx y hy => hnon x
        ⟨(hX (Nat.zero_le i)).trans hx.1,hx.2.trans hi⟩ y
        ⟨(hX (Nat.zero_le j)).trans hy.1,hy.2.trans hj⟩
    · intro x hx y hy
      have hu' := hrect i j hmem x (x+h) y (y+h) hx.1 (by linarith)
        (by rw [hstep]; linarith [hx.2]) hy.1 (by linarith) (by rw [hstep]; linarith [hy.2])
      rw [add_sub_cancel_left,add_sub_cancel_left] at hu'
      simpa only [pow_two,mul_assoc] using hu'
  have total := area_sum hc hX hnon ht
  rw [hz,he] at total
  have hcount' : (n : ℝ)*n ≤ 2*((clear X n S).card : ℝ) := by exact_mod_cast hcount
  have hC : 0 ≤ uniformSize p s := by
    have := sub_pos.mpr hp
    unfold uniformSize
    positivity
  calc
    _ = ((n : ℝ)*n/2)*(uniformSize p s*h^4) := by
      unfold h
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith only [hcount'] :
      (n : ℝ)*n/2 ≤ (clear X n S).card) (by positivity)).trans total

end FiniteHeightDeficit

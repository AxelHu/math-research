import FiniteHeightDeficit.Grid
import FiniteHeightDeficit.Mixed
import FiniteHeightDeficit.Normal

/-!
The geometric part of the pairwise lower bound. At least half the
cells satisfy the quantitative deficit inequality on every smaller
rectangle. The two adjustable coordinates are real variables, not
sampled values on a finite subgrid.
-/

noncomputable section
namespace FiniteHeightDeficit
open Finset MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U V W : Ω → ℝ} {p s : ℝ} {n : ℕ} {S : Finset ℝ} {X : ℕ → ℝ}

def deficit (p s : ℝ) (μ : Measure Ω) (U V W : Ω → ℝ) (x y : ℝ) :=
  normAt p s x y - support μ U V W x y

theorem many_rectangles (hp : 1 < p) (hs : 0 ≤ s)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (hS : ∀ r ∈ S, 0 < r) (hcover : ∀ w, 0 < U w → 0 < V w → U w/V w ∈ S)
    (hn : 4*S.card ≤ n) (hx : Monotone X) (hx0 : ∀ i, 0 ≤ X i)
    (hlo : 1 ≤ X 0) (hhi : X n ≤ 2)
    (hdom : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      support μ U V W x y ≤ normAt p s x y) :
    n*n ≤ 2*(clear X n S).card ∧
    ∀ i j, (i,j) ∈ clear X n S →
    ∀ a b c d, X i ≤ a → a < b → b ≤ X (i+1) → X j ≤ c → c < d → d ≤ X (j+1) →
      uniformSize p s * (b-a) * (d-c) ≤
        deficit p s μ U V W a d + deficit p s μ U V W b c := by
  refine ⟨clear_half hx hS hn,?_⟩
  intro i j hij a b c d hai hab hbi hcj hcd hdj
  have hg := (mem_sdiff.mp hij).1
  simp only [grid,mem_product,mem_range] at hg
  have ha := hlo.trans ((hx (Nat.zero_le i)).trans hai)
  have hb := hbi.trans ((hx hg.1).trans hhi)
  have hc := hlo.trans ((hx (Nat.zero_le j)).trans hcj)
  have hd := hdj.trans ((hx hg.2).trans hhi)
  have h₁ := norm_rectangle hp hs ha hab hb hc hcd hd
  have h₂ := support_rectangle hu hv hw hu0 hv0 hab.le hcd.le
    (fun w => by
      rcases no_cut hx0 hij (hu0 w) (hv0 w) (hcover w) with h|h
      · exact Or.inl ((mul_le_mul_of_nonneg_right hdj (hv0 w)).trans
          (h.trans (mul_le_mul_of_nonneg_right hai (hu0 w))))
      · exact Or.inr ((mul_le_mul_of_nonneg_right hbi (hu0 w)).trans
          (h.trans (mul_le_mul_of_nonneg_right hcj (hv0 w)))))
  have h₃ := hdom a ⟨ha,hab.le.trans hb⟩ c ⟨hc,hcd.le.trans hd⟩
  have h₄ := hdom b ⟨ha.trans hab.le,hb⟩ d ⟨hc.trans hcd.le,hd⟩
  unfold deficit
  linarith only [h₁,h₂,h₃,h₄]

end FiniteHeightDeficit

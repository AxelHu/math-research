import CutOverlaps.TaylorTests
import CutOverlaps.ReportSites

/-! Build the full chart on every accurate report cell.
The same anchor works for every window, proposal, and truth. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.TestGeometry
open Components Geometric Phase Angles Amplitude Grid

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] [CompactSpace J] {x : I} {y : 𝕜} {b N m a k l L M D B : ℕ}
    {P : Cells (Path A)} {d : Distortion.Data g Z} {C d₁ θ t L₀ : ℝ}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {c : ℕ → ℤ} {S : Set (Path A)} {e : Exponents d₁ (Fintype.card K)}
    {q : DyadicDraw p s f c k S m l e L}

theorem chart (pos : 0 < a) (sub : Z ⊆ I) (hx : (x:𝕜) ∈ Z) (hy : y ∈ Z)
    (apart : y ≠ x) (cost : d.C^(b+m) ≤ (2:ℝ)^(D*N))
    (small : 2*period (D*N) ≤ dist y (x:𝕜))
    (cs : Constants d C)
    (amplitudes : ∀ F : 𝕜 → 𝕜, Controlled J F → Estimates Z (x:𝕜) F C)
    (early : 2*L ≤ D*N) (depth : ∀ G : Word A l, Distortion.rank g x G+L ≤ D*N)
    (tiny : 4*C*period L ≤ 1) (range : 0 ≤ t) (thin : t ≤ 1)
    (slope : Fintype.card K * t ≤ e.τ)
    (width : Geometric.width A*N ≤ t*L) (budget : finalCost C ≤ B)
    (labels : Tight s q.label L) (acc : Accurate r.inner b P (period (2*(D*N))))
    (w : Path A) (loc : Localized r (a+3) N b L₀ (block b m w)) :
    Nonempty (DyadicChart q x θ (block b m w)
      ((P.pair (continuation A b m)).atPoint w) b N a D M B) := by
  let H := block b m w
  let V := anchor g (block 0 b w) H (x:𝕜)
  have bounds := anchor_bounds d (block 0 b w) H hx cost
  have nz : 0 ≤ V := zero_le_one.trans bounds.1
  let V' : ℝ≥0 := ⟨V,nz⟩
  refine ⟨⟨V',bounds.1,bounds.2,t,range,slope,?_⟩⟩
  intro j hj fine u hu v _ perm lo hi
  let F := contrast g (block 0 b v) (block 0 b u) ∘ product g H
  obtain ⟨W,word⟩ := join g (block 0 b u) H
  have eq : V * ‖F x‖ = gap r.inner b (centerAt r H x) V' u v := by
    unfold F
    rw [Function.comp_apply,product,eval_contrast r,Geometric.gap,dist_comm]
    rfl
  have window : Window d x W F V C t j L (D*N) M := by
    refine ⟨cs,hx,?_,amplitudes _ (controlled loc (reverse_relevant pos _ _ perm)),
      nz,bounds.2,early.trans hj,fine,thin,tiny,?_,eq.le.trans hi⟩
    · rw [word]
      exact report_scale sub hx hy apart cost small acc hu.1 H
    rw [eq]
    refine le_trans ?_ lo
    rw [tolerance_add]
    exact mul_le_mul_of_nonneg_left (tolerance_anti width) (period_pos _).le
  exact window.taylor sub word rfl labels (fun G => (depth G).trans hj) budget

end CutOverlaps.TestGeometry

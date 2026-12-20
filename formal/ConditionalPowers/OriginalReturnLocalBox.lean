import ConditionalPowers.OriginalReturnEntropyBound
import ConditionalPowers.OriginalReturnDyadic

/-! The actual local box estimate for analytic images of the original
product. It needs the tame plane cover and projected exact dimensions,
but no box estimate on the fractal image as an assumption. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation EntropyFromLabels

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : Sources F}

namespace Axes

theorem uniform_entropy (m : ℕ) (pos : 0 < (m : ℝ)) :
    (∑ _ : Fin m, (m : ℝ)⁻¹) = 1 ∧
      (∑ _ : Fin m, sh (m : ℝ)⁻¹) = log m := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sh,log_inv]
  constructor
  · exact mul_inv_cancel₀ pos.ne'
  · rw [neg_mul_neg,←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

theorem packing (A : S.Axes) (exactness : A.Exact) {K O : Set F} (ou : IsOpen O)
    (compact : IsCompact K) (inside : K ⊆ O) {G : F → Y}
    (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, ∀ᶠ t : ℝ in atTop,
      PackingBound (G '' (S.X ∩ K)) (b*exp (-t)) (exp (t*A.value O G+M)) := by
  obtain ⟨b,hb,M,event⟩ := A.entropy_bound exactness ou compact inside an cover
  refine ⟨b,hb,M,?_⟩
  filter_upwards [event] with t bound
  intro m y hy sep
  by_cases zero : m = 0
  · simpa only [zero,Nat.cast_zero] using (exp_pos (t*A.value O G+M)).le
  have pos : 0 < (m : ℝ) := by positivity
  have original (a : Fin m) : ∃ x : S.Product,
      (∀ i, x i ∈ carrier (S.arm i)) ∧ S.e x ∈ K ∧ G (S.e x) = y a := by
    obtain ⟨_,⟨⟨x,hx,rfl⟩,hk⟩,he⟩ := hy a
    exact ⟨x,hx,hk,he⟩
  choose x hx hk he using original
  have spaced (a c) (ne : a ≠ c) : b*exp (-t) < dist (G (S.e (x a))) (G (S.e (x c))) := by
    rw [he a,he c]
    exact sep a c ne
  obtain ⟨sum,ent⟩ := uniform_entropy m pos
  have h := bound m x hx hk spaced (fun _ => (m : ℝ)⁻¹)
    (fun _ => inv_pos.mpr pos) sum
  rw [ent] at h
  exact (log_le_iff_le_exp pos).mp h

theorem local_box (A : S.Axes) (exactness : A.Exact) {K O : Set F} (ou : IsOpen O)
    (compact : IsCompact K) (inside : K ⊆ O) {G : F → Y}
    (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    BoxProducts.coversAtMost (G '' (S.X ∩ K)) ⟨A.value O G,A.value_nonneg O G exactness⟩ := by
  obtain ⟨b,hb,M,h⟩ := A.packing exactness ou compact inside an cover
  exact dyadic hb h

end Axes

end ConditionalPowers.OriginalReturnProducts.Sources

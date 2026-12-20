import AnalyticOverlaps.FieldMetric
import AnalyticOverlaps.FieldExecutions

/-!
# The analytic neighborhood criterion for execution

It is enough to have analytic injective noncritical extensions to the
closure. A common lower Lipschitz constant is then a conclusion.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} [Finite ι] {φ : ι → ℂ → ℂ} {Ω K : Set ℂ} {i : ι}

lemma uniform_lower (hc : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ i, AnalyticOnNhd ℂ (φ i) K) (hi : ∀ i, InjOn (φ i) K)
    (hd : ∀ i, ∀ z ∈ K, deriv (φ i) z ≠ 0) (i : ι) :
    ∃ κ > 0, ∀ j, LowerOn K (φ j) κ := by
  classical
  letI := Fintype.ofFinite ι
  choose c hpos hbound using fun j => compact_lower hc hne (hf j) (hi j) (hd j)
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ c ⟨i, Finset.mem_univ _⟩
  refine ⟨c j, hpos j, ?_⟩
  intro k x hx y hy
  exact (mul_le_mul_of_nonneg_right (hmin k (Finset.mem_univ _)) (norm_nonneg _)).trans
    (hbound k x hx y hy)

variable {p q : ℕ → List ι} {e : ℕ → ℝ} {J : Set ℂ} {a C : ℝ}

theorem FastOn.embeddings (h : FastOn φ p q J C e)
    (hconv : Convex ℝ J) (hzero : (0 : ℂ) ∈ J) (hne : ∃ b ∈ J, b ≠ (0 : ℂ)) (hJ : J ⊆ Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hbd : Bornology.IsBounded Ω)
    (hf : ∀ j, AnalyticOnNhd ℂ (φ j) (closure Ω)) (hi : ∀ j, InjOn (φ j) (closure Ω))
    (hd : ∀ j, ∀ z ∈ closure Ω, deriv (φ j) z ≠ 0)
    (hr : ∀ j, RealOn Ω (φ j)) (hmap : ∀ j, MapsTo (φ j) Ω Ω)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j 0 = 0) :
    (∀ j, ProjectiveOn Ω (φ j)) ∨ PolynomialExecutions Ω φ := by
  have hb (j : ι) : Branch Ω (φ j) :=
    ⟨(hf j).mono subset_closure, hmap j, fun z hz => hd j z (subset_closure hz), hr j⟩
  obtain ⟨κ, hκ, hl⟩ := uniform_lower hbd.isCompact_closure
    ⟨0, subset_closure (hJ hzero)⟩ hf hi hd i
  exact h.executions hconv hzero hne hJ ho hc hbd hb hκ
    (fun j x hx y hy => hl j x (subset_closure hx) y (subset_closure hy)) hlin ha ha' hm

end AnalyticOverlaps.Field

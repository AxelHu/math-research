import AtomicProfiles.Limit
import AtomicProfiles.Reciprocal
import Mathlib.MeasureTheory.Measure.Support

/-! Recover finite topological support directly from a vanishing infimum. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Polynomial

variable {μ : Measure Torus} {m b : ℕ}

lemma first_iterate (b n : ℕ) (x : Torus) :
    first ((times b)^[n] x) = first x ^ (b^n) := by
  rw [first, iter_times, AddCircle.toCircle_nsmul, Circle.coe_pow]
  rfl

lemma norm_first (x : Torus) : ‖first x‖ = 1 := Circle.norm_coe _

lemma first_nonzero (x : Torus) : first x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_first]; exact one_ne_zero)

def AtMost (μ : Measure Torus) (n : ℕ) : Prop :=
  ∃ s : Finset Torus, s.card ≤ n ∧ μ.support ⊆ (s : Set Torus)

lemma roots_cover {p : ℂ[X]} {n : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    (he : ∀ᵐ x ∂μ, p.eval (first x) = 0) : AtMost μ n := by
  classical
  let s := p.roots.toFinset.preimage first first_injective.injOn
  refine ⟨s, ?_, Measure.support_subset_of_isClosed s.finite_toSet.isClosed ?_⟩
  · unfold s
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans (p.roots.toFinset_card_le.trans
      ((card_roots' p).trans hd))
  · change ∀ᵐ x ∂μ, x ∈ s
    filter_upwards [he] with x hx
    rw [Finset.mem_preimage, Multiset.mem_toFinset, mem_roots hp]
    exact hx

variable [IsProbabilityMeasure μ]

lemma zero_polynomial (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ)
    (hz : bestSq μ (times b) first m = 0) :
    ∃ w : Fin m → ℂ, (∀ i, w i ≠ 0) ∧
      ∀ᵐ x ∂μ, (annihilator b w 0).eval (first x) = 0 := by
  obtain ⟨w, hw⟩ := zero_recurrence h (first_coordinate hb h).mem hz
  refine ⟨fun i => (w i:ℂ), fun i => ?_, ?_⟩
  · exact norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)
  · filter_upwards [hw] with x hx
    apply (mul_eq_zero.mp _).resolve_left (first_nonzero x)
    rw [eval_annihilator hb]
    simpa only [first_iterate] using hx

theorem zero_support (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ)
    (hz : bestSq μ (times b) first m = 0) : AtMost μ (b^m-1) := by
  obtain ⟨w, hw, he⟩ := zero_polynomial hb h hz
  apply roots_cover _ _ he
  · intro heq
    have hn := annihilator_origin hb w hw
    rw [heq, eval_zero] at hn
    exact hn rfl
  · rw [annihilator_degree hb, Nat.zero_add]

end AtomicProfiles

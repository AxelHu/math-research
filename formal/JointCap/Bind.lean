import JointCap.System

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Family

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {K : Set (V →L[ℝ] Y)}

variable {a : Family V} {c : a.I → Family V}

theorem Valid.bind (h : a.Valid μ K) (hc : ∀ i, (c i).Valid μ K) :
    (a.bind c).Valid μ K := by
  constructor
  · intro ij
    exact mul_nonneg (h.nonneg ij.1) ((hc ij.1).nonneg ij.2)
  · change (∑ ij : (Σ i : a.I, (c i).I), a.p ij.1 * (c ij.1).p ij.2) = 1
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, a.p i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [← Finset.mul_sum, (hc i).total, mul_one]
      _ = 1 := h.total
  · intro ij
    exact ((a.U ij.1).opNorm_comp_le ((c ij.1).U ij.2)).trans
      (mul_le_one₀ (h.contract ij.1) (norm_nonneg _) ((hc ij.1).contract ij.2))
  · intro ij P hP
    exact (hc ij.1).stable ij.2 _ (h.stable ij.1 P hP)
  · intro s hs
    rw [h.law _ hs]
    change _ = ∑ ij : (Σ i : a.I, (c i).I),
      a.p ij.1 * (c ij.1).p ij.2 * μ.real ((a.bind c).atPoint ij ⁻¹' s)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hc i).law _ ((a.measurable_atPoint i) hs), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    have he : (a.bind c).atPoint ⟨i,j⟩ = a.atPoint i ∘ (c i).atPoint j :=
      funext (a.atPoint_bind c i j)
    rw [he, Set.preimage_comp]

/-- Stop on first crossing, including equality. Each child keeps all
labels even if two compositions agree as affine maps. -/
inductive First (a : Family V) : ℝ → Family V → Prop
  | halt {t : ℝ} (h : t ≤ 0) : First a t (unit V)
  | step {t : ℝ} (h : 0 < t) (f : a.I → Family V)
      (children : ∀ i, First a (t - a.duration i) (f i)) : First a t (a.bind f)

theorem First.valid {t : ℝ} {b : Family V} (ht : First a t b)
    (ha : a.Valid μ K) : b.Valid μ K := by
  induction ht with
  | halt h => exact valid_unit _ _
  | step h f children ih => exact ha.bind ih

omit [MeasurableSpace V] [BorelSpace V] in
theorem First.duration {t H : ℝ} {b : Family V} (ht : First a t b)
    (hH : ∀ i, a.duration i ≤ H) (hl : -H ≤ t) :
    ∀ j, t ≤ b.duration j ∧ b.duration j ≤ t + H := by
  induction ht with
  | halt h =>
    intro j
    exact ⟨h, show (0 : ℝ) ≤ _ by linarith⟩
  | @step t h f children ih =>
    rintro ⟨i,j⟩
    obtain ⟨h₁,h₂⟩ := ih i (by linarith [hH i]) j
    change t ≤ a.duration i + (f i).duration j ∧ a.duration i + (f i).duration j ≤ t + H
    constructor <;> linarith

end Family

end JointCap

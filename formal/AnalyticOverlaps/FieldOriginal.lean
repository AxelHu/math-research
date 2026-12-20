import AnalyticOverlaps.FieldCompare

/-!
# Producing a constant field from one sequence of positive word pairs

The difference on the comparison disk only has to be little-oh of
the lower Lipschitz bound for the first word. In particular the two
extended words have the same length, and both orientations have
analytic inverses on the prescribed inner compact sets.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω Ψ J : Set ℂ} {R r a σ d ρ D κ : ℝ}
variable {v : Bool → List ι} {ℓ : ℕ} {i : ι}

lemma lower_word (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ)
    (hl : ∀ i, LowerOn Ω (φ i) κ) (w : List ι) :
    LowerOn Ω (word φ w) (κ ^ w.length) := by
  induction w with
  | nil =>
    intro z _ y _
    simp [word]
  | cons i w ih =>
    intro z hz y hy
    rw [List.length_cons, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hl i z hz y hy)
      (pow_nonneg hκ.le _)).trans (ih _ ((hφ i).maps hz) _ ((hφ i).maps hy))

def discrepancies (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (p q : ℕ → List ι) : MapSeq :=
  fun j => discrepancy Ω (word φ (p j)) (word φ (q j))

theorem original_translations
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z) (ha : 0 < |a|) (ha' : |a| < 1)
    (hr : 0 < r) (hroom : closedBall (0 : ℂ) (64 * r) ⊆ Ω)
    (hc : IsCompact J) (hJ : J ⊆ closedBall 0 r)
    (hsub : J ⊆ Ψ) (hΨ : Ψ ⊆ closedBall 0 (2 * r))
    (hB : Blocks (word φ ∘ v) Ψ σ ρ D)
    (hS : Separated (word φ ∘ v) J σ d) (hv : ∀ s, (v s).length = ℓ)
    (he : ∀ j, (p j).length = (q j).length)
    (hne : ∀ᶠ j : ℕ in atTop, ¬ EqOn (word φ (p j)) (word φ (q j)) J)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ j : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) (32 * r),
      ‖word φ (q j) z - word φ (p j) z‖ ≤ κ ^ (p j).length * δ j) :
    Realized φ p q (discrepancies Ω φ p q) Ω J ℓ R := by
  have hclose : ∀ᶠ j : ℕ in atTop,
      Close Ω (word φ (p j)) (word φ (q j)) (κ ^ (p j).length) r (δ j) := by
    filter_upwards [hgap, hδ.eventually (gt_mem_nhds (by positivity : 0 < 4 * r))]
      with j hj hs
    exact ⟨branch_word hφ _, branch_word hφ _, ho, hroom, hr, lower_word hφ hκ hl _,
      pow_pos hκ _, hs.le, hj⟩
  apply local_translations hB hS hv ho hR hΩ hr hc hJ hsub hΨ (hφ i) hlin ha ha' he
  · filter_upwards [hclose, hne, hδ.eventually (gt_mem_nhds zero_lt_one)] with j hj hn hs
    exact hj.smallComparison hs.le hΨ hn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he'
  filter_upwards [hclose, hδ.eventually (gt_mem_nhds he')] with j hj hh z hz
  rw [dist_zero_left]
  exact (hj.bound (closedBall_subset_closedBall (by linarith : r ≤ 32 * r) (hJ hz))).trans_lt hh

end AnalyticOverlaps.Field

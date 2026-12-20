import AnalyticOverlaps.FieldInfinitesimal
import AnalyticOverlaps.FieldGenerated

/-!
# Simultaneous realization of the infinitesimal generators

There is one sequence of equal-length pairs and one signed step
sequence. Every fixed positive word, including the empty word, can
be appended to this same sequence to realize its inverse derivative.
The index after which the estimates hold may depend on that word.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω J : Set ℂ} {R S a κ : ℝ} {i j : ι} {W : MapSeq} {ℓ : ℕ}

/-- Actual lists, actual inverse branches and one common sequence T. -/
def CommonFamily (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (p q : ℕ → List ι)
    (W : MapSeq) (J : Set ℂ) (ℓ : ℕ) : Prop :=
  ∃ (x : ℕ → ℂ) (c k : ℕ) (t : ℕ → List ι) (U V : MapSeq) (T : ℕ → ℂ),
    Observes W x J ∧ 0 < c ∧ 0 < k ∧
    (∀ n, (t n).length = (k + ℓ) * depth (scaleBudget c (observation W x) n)) ∧
    ∀ w : List ι, Infinitesimal Ω φ
      (fun n => w ++ (t n ++ p n)) (fun n => w ++ (t n ++ q n))
      (conjugated Ω (word φ w) U) (conjugated Ω (word φ w) V)
      T (inverseDerivative (word φ w))

theorem Realized.family (h : Realized φ p q W Ω J ℓ R)
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 (R / 2))
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ) :
    CommonFamily Ω φ p q W J ℓ := by
  obtain ⟨x, c, k, t, G, U, V, hx, hc, hk, ht, _, htrans, hw⟩ := h
  exact ⟨x, c, k, t, U, V, steps G W, hx, hc, hk, ht, fun w =>
    htrans.infinitesimal ho hR hΩ hw w (branch_word hφ w)
      (pow_pos hκ w.length) (lower_word hφ hκ hl w)⟩

theorem generate_family
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) Ω)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖word φ (q n) z - word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    ∃ (r : ℝ) (ℓ : ℕ), 0 < r ∧ 64 * r ≤ S ∧ 0 < ℓ ∧
      CommonFamily Ω φ p q (discrepancies Ω φ p q) (closedBall 0 r) ℓ := by
  have hr : 0 < 2 * R := by positivity
  have hsub : Ω ⊆ closedBall 0 (2 * R) :=
    hΩ.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨r, l, hr', hs, hl', h⟩ :=
    generate_constant ho hc hr hsub hS hroom hφ hκ hl hlin ha ha' hj he hne hδ hgap
  exact ⟨r, l, hr', hs, hl', h.family ho hr (by simpa) hφ hκ hl⟩

end AnalyticOverlaps.Field

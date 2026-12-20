import HolomorphicOverlaps.PlaneAvoid

/-!
# One pair with an actual common inner word

The letters of the extension are retained. Equality to the normalized
analytic formulas is asserted only on the chart domain.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Sample {ι : Type*} (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (p q : List ι)
    (P Q : ℂ → ℂ) (c δ : ℂ) (R θ η : ℝ) : Prop where
  positive : Zoom P R θ c
  analytic : AnalyticOnNhd ℂ Q (closedBall 0 (2 * R))
  first : EqOn P (word φ p) Ω
  second : EqOn Q (word φ q) Ω
  nonzero : δ ≠ 0
  small : ‖δ / c‖ ≤ η
  displacement : ∀ z ∈ closedBall 0 (2 * R), ‖(Q z - P z) / δ - 1‖ ≤ θ

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ u : ℂ} {r M σ d R U L a θ : ℝ} {v : Bool → List ι} {m k : ℕ}

lemma gap_identity (φ : ι → ℂ → ℂ) (hM : 1 ≤ M) (p q : List ι) (z : ℂ) :
    ((2 * M : ℝ) : ℂ) * gap φ M p q z = word φ q z - word φ p z := by
  have hn := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith : 0 < 2 * M))
  exact mul_div_cancel₀ _ hn

theorem Selection.sample (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hk : Anchor Ω K φ) (hM : 1 ≤ M) (hb : Ω ⊆ closedBall 0 M)
    (hu : ScaleRoom r σ d (2 * M / r) R U) (p q : List ι)
    (hm : Marked (patch K r) (gap φ M p q) r σ d a p.length m)
    (ht : Ready σ d U r 0 (‖μ‖^k) a θ m) :
    ∃ (g : List ι) (P Q : ℂ → ℂ) (c δ : ℂ),
      Sample Ω φ (g ++ p) (g ++ q) P Q c δ R θ (2 * M * (1/2 : ℝ)^m) := by
  let u := μ^(k*m)
  have he : ‖u‖ = (‖μ‖^k)^m := by rw [← pow_mul, ← norm_pow]
  have hl : 0 < ‖μ‖^k := pow_pos (norm_pos_iff.mpr h.nonzero) _
  let W := gap φ M p q
  have ha : AnalyticOnNhd ℂ W Ω :=
    ((h.regular q).analytic.sub (h.regular p).analytic).div_const
  obtain ⟨w, hx, hn, hh⟩ := s.avoid ha hm hu hl ht
  let B := binaryList v m w
  let x := word φ B 0
  let P := shrink (word φ (B ++ p)) u
  let Q := shrink (word φ (B ++ q)) u
  let c := deriv (word φ (B ++ p)) 0 * u
  let δ := ((2 * M : ℝ) : ℂ) * W x
  obtain ⟨l, hlin⟩ := h.iterated (k*m)
  have hword (y : List ι) : EqOn (shrink (word φ (B ++ y)) u) (word φ ((l ++ B) ++ y)) Ω := by
    intro z hz
    rw [List.append_assoc, word_append φ l, Function.comp_apply, hlin z hz]
    rfl
  have hconst := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith : 0 < 2 * M))
  have hgap (z : ℂ) : Q z - P z = ((2 * M : ℝ) : ℂ) * W (word φ B (u*z)) := by
    unfold Q P shrink W
    rw [word_append, word_append, gap_identity φ hM]
    rfl
  refine ⟨l ++ B, P, Q, c, δ, s.outer_zoom h hk hb hu hl ht he w p hm.length,
    ?_, hword p, hword q, mul_ne_zero hconst hn, ?_, ?_⟩
  · exact (h.regular (B ++ q)).analytic.comp (analyticOnNhd_const.mul analyticOnNhd_id)
      (fun z hz => s.input hu hl ht he hz)
  · exact central_bound s.separated.positive hl (hm.small x hx) (s.combined hk h w p)
      he ht hM
  intro z hz
  rw [hgap, show δ = ((2 * M : ℝ) : ℂ) * W x from rfl, mul_div_mul_left _ _ hconst]
  exact hh _ (s.shrunk_image h hb hu hl ht he B hz)

end HolomorphicOverlaps

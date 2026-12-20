import HolomorphicOverlaps.PlaneBinary

/-!
# Exponential lower bounds and a common local derivative bound

Only one regular letter at a time is involved in the lower estimate.
The upper estimate uses Cauchy on the range of an arbitrary word, using
no contraction assumption on derivatives in the linearizing coordinate.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r M σ d : ℝ} {v : Bool → List ι}

lemma Selection.slope (s : Selection Ω K φ v r σ d) (hk : Anchor Ω K φ)
    (h : Chart Ω φ f μ) (p : List ι) (z : ℂ) (hz : z ∈ K) :
    σ ^ p.length ≤ ‖deriv (word φ p) z‖ := by
  induction p generalizing z with
  | nil => simp [word]
  | cons i p ih =>
    rw [word, (h.regular p).deriv_comp (h.letters i) (hk.inside hz), norm_mul,
      List.length_cons, pow_succ]
    exact mul_le_mul (ih _ (hk.invariant i hz)) (s.letters i z hz) s.separated.positive.le
      (norm_nonneg _)

lemma Selection.binary_slope (s : Selection Ω K φ v r σ d) (hk : Anchor Ω K φ)
    (h : Chart Ω φ f μ) {m : ℕ} (w : Fin m → Bool) :
    σ ^ m ≤ ‖deriv (word φ (binaryList v m w)) 0‖ := by
  induction m with
  | zero => simp [binaryList, word]
  | succ m ih =>
    let u := binaryList v m (fun j => w j.succ)
    have hu := word_maps hk.invariant u hk.zero
    rw [binaryList, word_append, (h.regular _).deriv_comp (h.regular _) h.zero, norm_mul,
      pow_succ', mul_comm σ]
    rw [mul_comm _ (‖deriv (word φ u) 0‖)]
    exact mul_le_mul (ih _) (s.blocks _ _ hu) s.separated.positive.le (norm_nonneg _)

lemma Selection.combined (s : Selection Ω K φ v r σ d) (hk : Anchor Ω K φ)
    (h : Chart Ω φ f μ) {m : ℕ} (w : Fin m → Bool) (p : List ι) :
    σ ^ p.length * σ ^ m ≤ ‖deriv (word φ (binaryList v m w ++ p)) 0‖ := by
  rw [word_append, (h.regular _).deriv_comp (h.regular _) h.zero, norm_mul]
  exact mul_le_mul (s.slope hk h _ _ (word_maps hk.invariant _ hk.zero))
    (s.binary_slope hk h w) (pow_nonneg s.separated.positive.le _) (norm_nonneg _)

lemma Selection.sub (s : Selection Ω K φ v r σ d) :
    closedBall (0 : ℂ) (32 * r) ⊆ Ω :=
  (closedBall_subset_closedBall (by linarith [s.radius] : 32 * r ≤ 64 * r)).trans s.room

lemma Selection.derivative (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hb : Ω ⊆ closedBall 0 M) (p : List ι)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (32 * r)) :
    ‖deriv (word φ p) z‖ ≤ (2 * M) / r := by
  have hr := s.radius
  have hk : ball z r ⊆ Ω := by
    intro y hy
    apply s.room
    rw [mem_closedBall]
    linarith [mem_ball.mp hy, mem_closedBall.mp hz, dist_triangle y z (0 : ℂ)]
  rw [← dslope_same]
  apply Complex.norm_dslope_le_div_of_mapsTo_ball
    (((h.regular p).analytic.mono hk).differentiableOn) _ (mem_ball_self hr)
  intro y hy
  rw [mem_closedBall]
  have he := mem_closedBall.mp (hb ((h.regular p).maps (hk hy)))
  have hd := mem_closedBall.mp (hb ((h.regular p).maps (s.sub hz)))
  linarith [dist_triangle (word φ p y) 0 (word φ p z), dist_comm 0 (word φ p z)]

lemma Selection.image (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hb : Ω ⊆ closedBall 0 M) (p : List ι)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (32 * r)) :
    dist (word φ p z) (word φ p 0) ≤ (2 * M / r) * ‖z‖ := by
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) (show 0 ≤ 32 * r by linarith [s.radius])
  rw [dist_eq_norm]
  simpa only [sub_zero] using
    (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => ((h.regular p).analytic y (s.sub hy)).differentiableAt)
      (fun _ hy => s.derivative h hb p hy) h₀ hz

end HolomorphicOverlaps

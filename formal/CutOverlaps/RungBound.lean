import CutOverlaps.RungMotion

/-! The relative pair estimate, uniform over all
relative grid shifts and including the near-terminal
and zero-distance cases. -/

noncomputable section
namespace CutOverlaps.Dictionary.Transfer.Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

theorem close (h : ℕ) (i j : Fin p.size)
    (near : (2:ℝ)^h * dist (p.value i) (p.value j) ≤ extent K) :
    (2:ℝ)^h * dist (p.value i) (p.value j) ≤
      q.chargeAt (h+q.L) (p.value i) + q.chargeAt (h+q.L) (p.value j) := by
  refine (q.lower h _ _).trans ?_
  rcases le_or_gt (h+q.L) (q.b+width K) with early|late
  · exact (q.early _ early i j).trans (le_add_of_nonneg_right (q.charge_nn _ _))
  refine (q.read.pair _ _ late (q.upper h _ _ near) (q.resolved i j)
    (q.exact_value i) (q.exact_value j)).trans ?_
  have nn := mul_nonneg (cap_nn (width K) (h+q.L) q.b) (extent_nn K)
  exact add_le_add (le_add_of_nonneg_left nn) (le_add_of_nonneg_left nn)

theorem at_grid (h : ℕ) (θ : K → Fin 3) (i j : Fin p.size)
    (same : ((Dyadic.euclidean K).three θ).cell h (p.value i) =
      ((Dyadic.euclidean K).three θ).cell h (p.value j)) :
    (2:ℝ)^h * dist (p.value i) (p.value j) ≤
      q.chargeAt (h+q.L) (p.value i) + q.chargeAt (h+q.L) (p.value j) :=
  q.close h i j (((Dyadic.euclidean K).three θ).small h _ _ same)

end CutOverlaps.Dictionary.Transfer.Board

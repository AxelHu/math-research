import ConditionalPowers.OriginalReturnScore
import ConditionalPowers.OriginalReturnMargin

/-! The same family works at all test planes. First take the infimum
of its actual rank-plus-dimension scores, then the supremum over
admissible systems. The support and plane cover constants are uniform. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation EntropyFromLabels

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : Sources F}

namespace Axes

theorem entropy_bound (A : S.Axes) (exactness : A.Exact) {K O : Set F} (ou : IsOpen O)
    (compact : IsCompact K) (inside : K ⊆ O) {G : F → Y}
    (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G) :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ m : ℕ, ∀ x : Fin m → S.Product,
      (∀ a i, x a i ∈ carrier (S.arm i)) → (∀ a, S.e (x a) ∈ K) →
      (∀ a c, a ≠ c → b * exp (-t) < dist (G (S.e (x a))) (G (S.e (x c)))) →
      ∀ p : Fin m → ℝ, (∀ a, 0 < p a) → ∑ a, p a = 1 →
        ∑ a, sh (p a) ≤ t * A.value O G + M := by
  obtain ⟨C,hC,common⟩ := simultaneous A
  obtain ⟨b,hb,M,event⟩ := A.margin ou compact inside an cover
  let W := M + ∑ i, A.cost C i
  refine ⟨b,hb,C*A.value O G+W,?_⟩
  filter_upwards [event,eventually_gt_atTop 1] with t margin ht
  intro m x hx hk sep p hp hs
  obtain ⟨B,ok,near⟩ := common t ht m x hx p hp hs
  have pos : 0 < t+C := by linarith
  have score : ((∑ a, sh (p a))-W)/(t+C) ≤ A.price O G B := by
    apply (A.price_glb O G exactness ok).2
    rintro _ ⟨P,rfl⟩
    apply (div_le_iff₀ pos).mpr
    have h := margin m x hx hk sep p hp hs P
    have j := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      near i (P.V i) (P.inv i) _ (A.measured exactness ok P i))
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at j
    unfold W atTest
    linarith only [h,j,mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (P.rank O G))]
  have k := (div_le_iff₀ pos).mp (score.trans (A.score_le O G exactness ok))
  linarith only [k]

end Axes

end ConditionalPowers.OriginalReturnProducts.Sources

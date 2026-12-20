import AnalyticOverlaps.GuardJoint

/-! Chain rule for a finite tilted product law. A later view need only
determine the preceding view and the new letter. This handles unrelated
additional information, and events with auxiliary randomness. -/

noncomputable section
namespace AnalyticOverlaps.Guard
open Finset Real AnalyticOverlaps.Test

variable {Ω P T U X : Type*} [Fintype Ω] [Fintype P] [Fintype T] [Fintype U]
    [Fintype X] [DecidableEq P] [DecidableEq T] [DecidableEq U] [DecidableEq X]

omit [DecidableEq P] [DecidableEq U] in
lemma penalty_row_difference {w a b : P → ℝ} {q : ℝ} (hq : 0 < q)
    (h : ∀ x, a x = 0 → w x = 0) (h' : ∀ x, b x = 0 → w x = 0)
    (hm : ∑ x, a x = ∑ x, b x) :
    penalty w (fun x => q*b x) =
      penalty w (fun x => q*a x) + ∑ x, w x * (log (a x) - log (b x)) := by
  rw [penalty_scale hq h', penalty_scale hq h, hm]
  simp only [mul_sub, sum_sub_distrib]
  ring

omit [DecidableEq P] [DecidableEq U] in
lemma penalty_chain {w : U → P → ℝ} {b : P → ℝ} {q : U → ℝ}
    (hw : ∀ u x, 0 ≤ w u x) (hq : ∀ u, 0 < q u)
    (hs : ∀ x, b x = 0 → marginal w x = 0)
    (hm : ∑ x, marginal w x = ∑ x, b x) :
    penalty (fun z : U × P => w z.1 z.2) (fun z => q z.1 * b z.2) =
    fee w q + penalty (marginal w) b := by
  have he (u : U) := penalty_row_difference (hq u) (marginal_support hw u)
    (fun x h => marginal_support hw u x (hs x h)) hm
  have hp : penalty (marginal w) b =
      ∑ x, marginal w x * (log (marginal w x) - log (b x)) := by
    simp only [penalty,cost,L,mul_sub,sum_add_distrib,sum_sub_distrib]
    linarith
  rw [hp]
  unfold penalty
  rw [Fintype.sum_prod_type]
  change (∑ u, penalty (w u) (fun x => q u * b x)) = _
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset P))]
  simp only [← sum_mul]
  rfl

def history (w w₀ : Ω → ℝ) (H : Ω → P) :=
  penalty (aggregate H w) (aggregate H w₀)

lemma history_mono {w w₀ : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hs : ∀ i, w₀ i = 0 → w i = 0) (H : Ω → T) (f : T → P) :
    history w w₀ (f ∘ H) ≤ history w w₀ H := by
  unfold history
  rw [← aggregate_comp, ← aggregate_comp]
  exact penalty_aggregate _ (aggregate_nonneg H hw) (aggregate_nonneg H hw₀)
    (aggregate_support H hw₀ hs)

lemma fee_history {w w₀ : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hs : ∀ i, w₀ i = 0 → w i = 0) (hm : ∑ i, w i = ∑ i, w₀ i)
    (A : Ω → U) (H : Ω → P) {q : U → ℝ} (hq : ∀ u, 0 < q u)
    (hind : ∀ u x, joint w₀ A H u x = q u * aggregate H w₀ x) :
    history w w₀ (fun i => (A i, H i)) =
      fee (joint w A H) q + history w w₀ H := by
  have hb : aggregate (fun i => (A i, H i)) w₀ =
      fun z => q z.1 * aggregate H w₀ z.2 :=
    funext fun z => hind z.1 z.2
  have ht : ∑ x, marginal (joint w A H) x = ∑ x, aggregate H w₀ x := by
    rw [joint_marginal,aggregate_total,aggregate_total,hm]
  have hs' : ∀ x, aggregate H w₀ x = 0 → marginal (joint w A H) x = 0 := by
    rw [joint_marginal]
    exact aggregate_support H hw₀ hs
  have he := penalty_chain (joint_nonneg hw A H) hq hs' ht
  rw [joint_marginal] at he
  unfold history
  rw [hb]
  exact he

theorem fee_bounded {w w₀ : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hs : ∀ i, w₀ i = 0 → w i = 0) (hm : ∑ i, w i = ∑ i, w₀ i)
    (A : Ω → U) (H : Ω → P) (J : Ω → T) (x : P → X) {q : U → ℝ}
    (hq : ∀ u, 0 < q u)
    (hind : ∀ u p, joint w₀ A H u p = q u * aggregate H w₀ p)
    (hread : ∃ f : T → U × P, ∀ i, f (J i) = (A i, H i)) :
    fee (joint w A (x ∘ H)) q + history w w₀ H ≤ history w w₀ J := by
  apply (add_le_add (fee_map hw A H x hq) (le_refl _)).trans
  rw [← fee_history hw hw₀ hs hm A H hq hind]
  obtain ⟨f,hf⟩ := hread
  have he : (fun i => (A i, H i)) = f ∘ J := funext fun i => (hf i).symm
  rw [he]
  exact history_mono hw hw₀ hs J f

end AnalyticOverlaps.Guard

import HolomorphicOverlaps.PlaneRigidity

/-!
# A direct matched-mass obstruction for genuine conditional histories

This form does not go through the short-core criterion. It uses the
same supported partial matchings selected by the information step.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Guard

variable {I U ι κ : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {m : ℕ} {c : Coding ι U m} {W : κ → List (Packet ι)} {u : Bool → κ}
  {w₀ : I → ℝ} {E : I → Prop} {C N : Cut I} {α d : ℝ}

def Prevents (T : Transition w₀ E C N U) (W : κ → List (Packet ι))
    (c : Coding ι U m) (u : Bool → κ) : Prop :=
  ∀ f, T.Supported f → ∀ w : I → ℝ, (∀ y, 0 ≤ w y) → ∑ y, w y = 1 →
    ¬ ∀ s, loss (graph W c f (u s)) w w ≤ 1/10

theorem Prevents.increment [Nonempty I] {T : Transition w₀ E C N U}
    (h : Prevents T W c u) (hd : Threshold W α d) (hmin : ∀ i, α ≤ T.q i)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (ht : ∑ i, w₀ i = 1) (hp : 0 < probability w₀ E) :
    (α * d)^2 / 16 ≤ potential (condition w₀ E) w₀ N - potential (condition w₀ E) w₀ C := by
  have hw := joint_nonneg (condition_nonneg hw₀ hp) T.symbol N.label
  have h₁ : ∑ y, marginal (joint (condition w₀ E) T.symbol N.label) y = 1 := by
    rw [joint_marginal, aggregate_total, condition_total hp]
  refine le_trans ?_ (T.step_le hw₀ ht hp)
  by_contra! hsmall
  apply h _ (T.selected_supported hw₀ hp) _ (marginal_nonneg hw) h₁
  intro s
  refine (travel_of_small_step hw T.pos h₁ hd.floor hd.positive hd.size hmin hsmall.le
    (reports c (W (u s)))).trans ?_
  simpa only [reports, List.length_map] using hd.length (u s)

end HolomorphicOverlaps.Packet

import CutOverlaps.PacketGainGuardChain

/-! Two-sided suppression with a single propagation of the
terminal precision. The hypotheses are local at marked steps. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

open HolomorphicOverlaps HolomorphicOverlaps.Packet AnalyticOverlaps.Field
variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    (e : I ≃ (J → U)) (v : U)

variable [LinearOrder J] {Ω K : Set ℂ} {B : U → ℂ → ℂ}
    {σ cost : ℝ} {M : ℕ} {E : I → Prop}

structure Marked (Ω K : Set ℂ) (B : U → ℂ → ℂ) (σ : ℝ) (M : ℕ)
    (E : I → Prop) (j : J) (P Q : I → ℂ → ℂ) (k : ℕ) : Prop where
  pos : 0 < k
  pre : ∀ i, E i → ∀ z ∈ Ω, ‖P i z - z‖ ≤ σ
  post : ∀ i, E i → ∀ z ∈ Ω, ‖Q i z - z‖ ≤ σ
  know : ∀ i, E i → ∀ a, E a → (∀ b < j, e a b = e i b) → ∀ z ∈ Ω, P a z = P i z
  identify : ∀ i, E i → ∀ a, E a → (∀ b > j, e a b = e i b) →
    ∀ z ∈ Ω, ‖Q a z - Q i z‖ ≤ (1/2:ℝ)^(M*k)
  step : ∀ i, E i → ∀ z ∈ Ω, P i (B (e i j) z) = B (e i j) (Q i z)
  move : ∀ i, E i → Moves Ω K (Q i) ((1/2:ℝ)^k)

variable [Nonempty I] [Nonempty U]

omit [Nonempty U] in
theorem local_fee (h : Charge Ω K B σ M cost) (hp : 0 < probability flat E)
    {j : J} {P Q : I → ℂ → ℂ} {k : ℕ} (t : Marked e Ω K B σ M E j P Q k) :
    cost ≤ entry e v E j + entry (J := Jᵒᵈ) e v E j := by
  let a := (Fintype.card I:ℝ)⁻¹ / probability flat E
  have hw : layer E a = condition flat E := rfl
  have mass : ∑ i, layer E a i = 1 := by rw [hw, condition_total hp]
  refine h I E a (fun i => e i j) (mask e v (Set.Iio j)) (mask e v (Set.Ioi j))
    P Q k (by unfold a; positivity) mass t.pos ⟨t.pre,?_⟩ ⟨t.post,?_⟩ t.step t.move
  · intro i hi z hz eq x hx
    rw [t.know i hi z hz ((mask_eq e v _).mp eq) _ hx,sub_self,norm_zero]
    positivity
  intro i hi z hz eq
  exact t.identify i hi z hz ((mask_eq e v _).mp eq)

theorem entry_nonneg (hp : 0 < probability flat E) (j : J) :
    0 ≤ entry e v E j :=
  fee_pos (joint_nonneg (condition_nonneg (fun i => (flat_pos i).le) hp) _ _) flat_pos

include v in
theorem suppress [Fintype J] (h : Charge Ω K B σ M cost)
    (g : Finset J) (sel : ∀ j ∈ g, ∃ P Q k, Marked e Ω K B σ M E j P Q k) :
    probability flat E ≤ Real.exp (-(g.card*cost)/2) := by
  by_cases hp : 0 < probability flat E
  · let a j := entry e v E j + entry (J := Jᵒᵈ) e v E j
    have lower : g.card*cost ≤ ∑ j ∈ g, a j := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨P,Q,k,t⟩ := sel j hj
      exact local_fee e v h hp t
    have more : ∑ j ∈ g, a j ≤ ∑ j, a j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        add_nonneg (entry_nonneg e v hp j) (entry_nonneg (J := Jᵒᵈ) e v hp j)
    have lim := lower.trans more
    unfold a at lim
    rw [sum_add_distrib] at lim
    have h₁ := spend e v hp
    have h₂ : (∑ j : J, entry (J := Jᵒᵈ) e v E j) ≤ -Real.log (probability flat E) :=
      spend (J := Jᵒᵈ) e v hp
    apply (Real.log_le_iff_le_exp hp).mp
    linarith
  exact (not_lt.mp hp).trans (Real.exp_pos _).le

end DistinctPressure.PacketGain.Guarding

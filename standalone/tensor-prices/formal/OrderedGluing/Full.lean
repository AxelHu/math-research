module

public import OrderedGluing.Step
public import OrderedPhases.Power

@[expose] public section

/-!
# Common gluing for all product inputs

The combinatorial tree gives the analytic estimate required by
OrderedPhases.Power.Gluing. The exponent does not depend on laws,
phase functions or the number of independent inputs.
-/

noncomputable section

namespace OrderedPhases.Power

open Link Stack

variable {X J D I : Type}

theorem no_players [Fintype X] [Fintype J] [IsEmpty J] [Fintype I] [DecidableEq I] (L : J → X → D)
    (μ : I → Law X) (q : I → X → Circle) :
    joint L μ q ≤ ∏ i, ‖mean (μ i) (q i)‖ := by
  have : Nonempty (J → (I → D) → Ball) := ⟨fun _ _ => neutral⟩
  apply ciSup_le
  intro f
  let g : I → J → D → Ball := fun _ _ _ => neutral
  have hf : f = productTest g := Subsingleton.elim _ _
  rw [hf, product_payoff, norm_prod]
  simp [payoff, mean]

theorem Tree.glues {L : J → X → D} {w : Word X} {m : ℕ}
    (h : Tree L w m) : ∀ [Fintype X] [Fintype J], Glues L w m := by
  classical
  induction h with
  | @stop J X L w h =>
    intro _ _ I _ _ μ q τ ht hm
    have := h
    refine ⟨X, inferInstance, μ, q, w, rfl, fun i => rfl, ?_, ?_⟩
    · simpa using hm
    simpa using no_players L μ q
  | @glue J X L w S t n _ lift _ ih =>
    intro _ _ I _ _ μ q τ ht hm
    let K := bundle L S
    have hp : ∀ i x, 0 < (μ i).mass x := fun i x => ht.trans_le (hm i x)
    let ν := laws K μ hp
    let Z := fun i => phase K (q i)
    have hf : ∀ i y, τ^2 ≤ (ν i).mass y :=
      fun i => law_floor K (μ i) ht (hm i) (hp i)
    obtain ⟨Y, hY, ξ, V, v, hl, he, ha, hb⟩ := ih I ν Z (τ^2) (pow_pos ht _) hf
    refine ⟨Y, hY, ξ, V, v, hl.trans lift.size, fun i =>
      (he i).trans (lift.phase_eq (q i)), ?_, ?_⟩
    · rw [pow_succ', pow_mul]
      exact ha
    rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (joint_sq L S μ q hp) _).trans hb

variable [Fintype X] [Fintype J]

/-- The gluing assumption from the power argument now follows
without any extra conditions on the challenge or the questions. -/
theorem gluing (L : J → X → D) : Gluing L := by
  intro w h
  obtain ⟨m, _, ht⟩ := tree L w h
  exact ⟨m, ht.glues⟩

theorem uniform_of_lifts [Nonempty X] [Fintype D] [DecidableEq X] [DecidableEq D]
    (L : J → X → D) (hs : Separates L) (hl : Lifts L) {τ : ℝ} (ht : 0 < τ) :
    Uniform L τ := uniform L τ hs hl (gluing L) ht

end OrderedPhases.Power

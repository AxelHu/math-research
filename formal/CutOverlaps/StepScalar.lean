import CutOverlaps.StepCredit

/-! Uniform entropy growth under a long noisy word. All constants
are fixed before the grid, the outer product, the input point, and
the independent noise law. -/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Step
open TestGeometry GroupGain Continuations

universe u
variable {A : Type u} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {𝕜 : Type*} [RCLike 𝕜] {f : A → 𝕜 → 𝕜}
    {Z : Set 𝕜}

theorem Scalar.increments (q : Scalar f Z) (d : Distortion.Data f Z) (live : Z.Nonempty)
    (p : Process A) (hp : p.Positive) (sep : q.Separated) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ᶠ L : ℕ in atTop,
      ∀ b : ℕ, C*(L+1) ≤ b → ∀ W : Word A b, ∀ x ∈ Z,
        Increment (Angles.marginal p b) L δ c (fun v => q.signal W (product f v x)) := by
  obtain ⟨D,slow⟩ := derivative_drop d live
  obtain ⟨a,h,pa,ph,anchors⟩ := sep
  intro δ hδ _
  let η := δ * Real.log 2 / 4
  have pos : 0 < η := div_pos (mul_pos hδ log_two_pos) (by norm_num)
  obtain ⟨M⟩ := margins pa ph pos D
  obtain ⟨l,u,v,pair⟩ := anchors M.ξ M.fresh
  obtain ⟨B,_,window⟩ := linear_window d live M.start
  obtain ⟨ε,hε,budget⟩ := Step.allowance D B pos
  obtain ⟨κ,hκ,_,tail⟩ := p.tail hp l hε
  refine ⟨income κ M.gain η D l,income_pos hκ (M.gain_pos pos) pos _ _,B+l,?_⟩
  filter_upwards [eventually_gt_atTop 0,detected.{u} hδ M.K] with L hl hd
  intro b hb W z hz Y _ _ _ μ _ x deficit
  obtain ⟨U,us,many,det⟩ := hd μ x deficit
  have room : B*(L+1)+l ≤ b := by
    rw [add_mul] at hb
    exact le_trans (Nat.add_le_add_left
      (show l ≤ l*(L+1) by rw [Nat.mul_succ]; omega) _) hb
  have amount : 2*η*L ≤ U.card := by
    unfold η
    linarith only [many]
  exact credit d.forward hz hp pa ph pos M pair hκ W room slow us det
    (fun w i hi => window w L i (Nat.le_of_lt_succ (Finset.mem_range.mp (us hi))))
    tail amount (budget L hl) hl

end CutOverlaps.Step

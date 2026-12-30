module

public import PricePlane.Power
public import PricePlane.Segments

/-!
# The correlated two-corner construction for moving a complete record

A single common bit chooses all left or all right placements. The split
tree simulates this law with arbitrary many output sites and arbitrary
auxiliary dimensions. The relative error from using a small weight is
uniform if the initial price is bounded below by minus the relocation
budget. No translation invariance is needed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane
open Real Filter

variable {I : Type*} [DecidableEq I] [Fintype I]

def commonBit (I : Type*) [DecidableEq I] [Fintype I] {θ : ℝ} (h : θ ∈ Set.Ioo 0 1) : Law I :=
  (Law.point (fun _ => false)).mix (Law.point (fun _ => true)) θ ⟨h.1.le,h.2.le⟩

theorem common_marginal {θ : ℝ} (h : θ ∈ Set.Ioo 0 1) :
    marginal (commonBit I h) = fun _ => θ := by
  funext i
  simp [marginal,commonBit,Law.mix_mean,bit]

theorem common_mean {θ : ℝ} (h : θ ∈ Set.Ioo 0 1)
    {T : Table I} {P B M : ℝ} (hm : -M ≤ P)
    (left : T (fun _ => false) ≤ P + θ/(1-θ)*M)
    (right : T (fun _ => true) ≤ B/θ) :
    (commonBit I h).mean T ≤ P+B+2*θ*M := by
  rw [commonBit,Law.mix_mean,Law.point_mean,Law.point_mean]
  have hp := sub_pos.mpr h.2
  apply (add_le_add (mul_le_mul_of_nonneg_left left hp.le)
    (mul_le_mul_of_nonneg_left right h.1.le)).trans
  rw [mul_add,← mul_assoc (1-θ),mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ h.1.ne']
  linarith [mul_le_mul_of_nonneg_left hm h.1.le]

theorem choose_weight {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 1 ∧ 2*θ*C ≤ ε/2 := by
  let θ := min (1/2) (ε/(4*(|C|+1)))
  have hθ : 0 < θ := by unfold θ; positivity
  have h : θ ≤ ε/(4*(|C|+1)) := min_le_right _ _
  refine ⟨θ,⟨hθ,(min_le_left _ _).trans_lt (by norm_num)⟩,?_⟩
  linarith [(le_div_iff₀ (by positivity)).mp h,
    mul_le_mul_of_nonneg_left (le_abs_self C) hθ.le]

/-- The two endpoint price bounds are inputs of the table optimization.
The first uses a small radial enlargement. The second can be the cost of
one EPR of length scaled by the reciprocal weight. -/
theorem displacement_execution {A : Type*} {ε : ℝ} (hε : 0 < ε) (C lam : ℝ) :
    ∃ θ : ℝ, θ ∈ Set.Ioo 0 1 ∧ ∀ K : ℝ, ∃ s : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ G : Geometry I, (∀ i, G.l i ≤ K*R) → ∀ merge : ℝ, ∀ᶠ n : ℕ in atTop,
      0 < n ∧ ∀ (T : Table I) (P B : ℝ), Caps G.cap T →
      let D := ∑ i, log (G.d i);
      -(C*R*D) ≤ P → T (fun _ => false) ≤ P + θ/(1-θ)*(C*R*D) →
      T (fun _ => true) ≤ B/θ → ∀ X : G.Single A,
      ∃ u, Execution G n (fun _ => θ) lam merge (G.tensorPower n X)
        (fun x => n*T x) (rounds I s) u ∧ u ≤ n * (P+B+ε*R*D) := by
  obtain ⟨θ,hθ,hc⟩ := choose_weight hε C
  refine ⟨θ,hθ,?_⟩
  intro K
  obtain ⟨s,hs⟩ := uniform_execution (I := I) (A := A) (half_pos hε) K lam
  refine ⟨s,?_⟩
  filter_upwards [hs,eventually_ge_atTop 0] with R hr hR
  intro G hl merge
  filter_upwards [hr G hl merge] with n hn
  refine ⟨hn.1,?_⟩
  intro T P B cap D hm left right X
  obtain ⟨u,hu,he⟩ := hn.2 _ T (commonBit I hθ) (fun _ => ⟨hθ.1.le,hθ.2.le⟩)
    cap (common_marginal hθ) X
  refine ⟨u,hu,he.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => log_natCast_nonneg _
  change (commonBit I hθ).mean T + ε/2*R*D ≤ _
  linarith [common_mean hθ hm left right, mul_le_mul_of_nonneg_right hc (mul_nonneg hR hd)]

end PhasePrices.Plane

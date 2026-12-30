module

public import NormWires.Sharp

@[expose] public section

/-!
# Eliminating shared labels from a Lipschitz witness

For each participant set T of size at least two, the calibration gives
a slope a(T). A label of weight w has witness value w a(T) and response
w at the probes not containing T, zero elsewhere. A single correction
kills every such label, for all T and all weights simultaneously.
In particular w may be the logarithm of a label dimension in any fixed
base, provided the same base is used for both measurements.

The correction preserves every gap invisible to the probes, up to one
common normalization. The denominator can be the slope-dependent charge,
the uniform budget 3^m − 2·2^m + 1 for slopes bounded by one, or the more
conservative 3^m − 2m in the unit-label statement. The uniform budget
is sharp for these hypotheses, as shown by Sharp.attainable_iff.
-/

noncomputable section

namespace NormWires

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]
    {M : Type*} [CommMonoid M] {d : M → M → ℝ} {f : M → ℝ}
    {h : Finset I → M → ℝ}

/-- Simultaneous elimination at any scale. Both the labels and the
pairs whose gaps are to be retained can be chosen after the witness.
The slopes need not be bounded if the denominator covers their charge. -/
theorem eliminate_scaled (a : Finset I → ℝ) {C : ℝ}
    (hf : Admissible d f) (hh : ∀ B, Admissible d (h B)) (hC : charge a ≤ C) :
    ∃ g : M → ℝ, Admissible d g ∧
      (∀ (T : Finset I), 2 ≤ T.card → ∀ (w : ℝ) (u : M),
        f u = w * a T → (∀ B, h B u = if T ⊆ B then 0 else w) → g u = 0) ∧
      ∀ X Y : M, (∀ B, h B X = h B Y) → g Y - g X = (f Y - f X) / C := by
  have hc := (charge_pos a).trans_le hC
  refine ⟨fun u => corrected f h a u / C,⟨?_,?_⟩,?_,?_⟩
  · intro u v
    rw [corrected_mul a hf hh,add_div]
  · intro u v
    rw [← sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm (d u v)]
    exact (corrected_lip a hf hh u v).trans
      (mul_le_mul_of_nonneg_right hC (hf.nonneg u v))
  · intro T ht w u hu hw
    have he (B) : h B u = w * response B T := by
      rw [hw,response]
      split <;> simp
    change corrected f h a u / C = 0
    rw [corrected_zero a ht hu he,zero_div]
  · intro X Y he
    rw [← sub_div,corrected_gap a he]

/-- One witness for a family of labels indexed by an arbitrary type D.
For the usual dimension convention take the weight to be log₂ of the
dimension. The calibration assumptions only concern supports of size
at least two. The same witness works for all dimensions. -/
theorem eliminate_family {D : Type*} (γ : Finset I → D → M) (w : D → ℝ)
    (a : Finset I → ℝ) (hm : 2 ≤ Fintype.card I)
    (hf : Admissible d f) (hh : ∀ B, Admissible d (h B))
    (ha : ∀ S, 2 ≤ S.card → |a S| ≤ 1)
    (hγ : ∀ S, 2 ≤ S.card → ∀ k, f (γ S k) = w k * a S)
    (hw : ∀ S, 2 ≤ S.card → ∀ k B, h B (γ S k) = if S ⊆ B then 0 else w k) :
    ∃ g : M → ℝ, Admissible d g ∧
      (∀ S, 2 ≤ S.card → ∀ k, g (γ S k) = 0) ∧
      ∀ X Y : M, (∀ B, h B X = h B Y) →
        g Y - g X = (f Y - f X) / budget (Fintype.card I) := by
  obtain ⟨g,hg,hzero,hgap⟩ := eliminate_scaled a hf hh (charge_le hm ha)
  exact ⟨g,hg,fun S hs k => hzero S hs _ _ (hγ S hs k) (hw S hs k),hgap⟩

/-- The unit-label conclusion with any denominator covering the uniform budget. -/
theorem eliminate_unit (γ : Finset I → M) {X Y : M} {C : ℝ}
    (hm : 2 ≤ Fintype.card I) (hC : budget (Fintype.card I) ≤ C)
    (hf : Admissible d f) (hh : ∀ B, Admissible d (h B))
    (he : ∀ B, h B X = h B Y)
    (hw : ∀ S, 2 ≤ S.card → ∀ B, h B (γ S) = if S ⊆ B then 0 else 1)
    (hb : ∀ S, 2 ≤ S.card → |f (γ S)| ≤ 1) :
    ∃ g : M → ℝ, Admissible d g ∧ (∀ S, 2 ≤ S.card → g (γ S) = 0) ∧
      g Y - g X = (f Y - f X) / C := by
  let a := fun S => f (γ S)
  have hcost := (charge_le (a := a) hm hb).trans hC
  obtain ⟨g,hg,hzero,hgap⟩ := eliminate_scaled a hf hh hcost
  refine ⟨g,hg,fun S hs => ?_,hgap X Y he⟩
  exact hzero S hs 1 (γ S) (one_mul _).symm (hw S hs)

/-- Unit labels on all nonsingleton supports. The conventional
denominator is obtained by allowing slack in the Lipschitz estimate. -/
theorem eliminate (γ : Finset I → M) {X Y : M} (hm : 2 ≤ Fintype.card I)
    (hf : Admissible d f) (hh : ∀ B, Admissible d (h B))
    (he : ∀ B, h B X = h B Y)
    (hw : ∀ S, 2 ≤ S.card → ∀ B, h B (γ S) = if S ⊆ B then 0 else 1)
    (hb : ∀ S, 2 ≤ S.card → |f (γ S)| ≤ 1) :
    ∃ g : M → ℝ, Admissible d g ∧ (∀ S, 2 ≤ S.card → g (γ S) = 0) ∧
      g Y - g X = (f Y - f X) / (3^Fintype.card I - 2 * (Fintype.card I : ℝ)) :=
  eliminate_unit γ hm (budget_le _) hf hh he hw hb

namespace Sharp

/-- On this one model the feasible positive denominators form the interval
starting at the uniform budget. The upper bound works on every monoid. -/
theorem attainable_iff (hm : 2 ≤ Fintype.card I) {C : ℝ} (hC : 0 < C) :
    (∃ g : Model I → ℝ, Admissible cost g ∧
      (∀ S, 2 ≤ S.card → g (label S) = 0) ∧
      g (endpoint I) - g 1 = (axis (endpoint I) - axis (1 : Model I)) / C) ↔
      budget (Fintype.card I) ≤ C := by
  constructor
  · rintro ⟨g,hg,hz,he⟩
    exact lower_bound hm hC hg hz he
  intro hc
  exact eliminate_unit label hm hc axis_admissible probe_admissible endpoint_invisible
    (fun S _ B => label_response S B) (fun S _ => (label_slope S).le)

end Sharp

end NormWires

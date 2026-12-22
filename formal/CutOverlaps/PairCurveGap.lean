import CutOverlaps.PairCurvePadding
import AnalyticOverlaps.FieldWordGap

/-! Adding the same fixed inner linear word preserves the
superexponential comparison with the lower Lipschitz bound. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Padding

variable {A : Type*} {U K : Set ℂ} {f : A → ℂ → ℂ} (t : Padding U f)
    {p q : ℕ → List A} {D : ℝ} {e : ℕ → ℝ}

theorem gap [Finite A] (fast : FastOn f p q K D e)
    (inv : MapsTo (f t.ref) K K) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ j : ℕ in atTop, ∀ z ∈ K,
        ‖word f (t.pad (q j)) z - word f (t.pad (p j)) z‖ ≤
          t.κ ^ (t.pad (p j)).length * δ j := by
  let δ := fun j => (1/2:ℝ)^(p j).length / t.κ^t.n
  have tend : Tendsto δ atTop (𝓝 0) := by
    have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    simpa only [zero_div,Function.comp_def] using (tiny.comp fast.grows).div_const (t.κ^t.n)
  refine ⟨δ,tend,?_⟩
  have stay (n : ℕ) : MapsTo (word f (List.replicate n t.ref)) K K := by
    induction n with
    | zero => exact mapsTo_id _
    | succ n ih => rw [List.replicate_succ,word]; exact ih.comp inv
  filter_upwards [fast.bound,fast.geometric (half_pos t.pos)] with j hj hsmall z hz
  rw [pad_length,pad,pad,word_append,word_append,comp_apply,comp_apply]
  refine ((hj _ (stay t.n hz)).trans hsmall).trans_eq ?_
  have nz := pow_ne_zero t.n t.pos.ne'
  unfold δ
  rw [pow_add,mul_comm (t.κ^t.n),mul_assoc,mul_div_cancel₀ _ nz,←mul_pow]
  congr 1
  ring

end CutOverlaps.Curve.Padding
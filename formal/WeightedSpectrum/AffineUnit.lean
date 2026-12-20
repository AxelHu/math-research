import WeightedSpectrum.AffineBranches
import WeightedSpectrum.AffineHalve
import WeightedSpectrum.AffineMaximum

/-! The explicit instance in unit-interval coordinates. Both laws
use exactly the same iid source. Every finite optimization is attained. -/

noncomputable section
namespace WeightedSpectrum.Affine.Example
open MeasureTheory Filter

def projected : Measure ℝ := (streamLaw (model.symbolLaw α)).map model.unitCode

theorem projected_eq : projected = halve spatial := by
  rw [halve, spatial, System.imageLaw, Measure.map_map measurable_half model.code_measurable]
  rfl

instance projected_prob : IsProbabilityMeasure projected := by
  rw [projected_eq]
  infer_instance

theorem unit_map_mass (n : ℕ) (w : Word) :
    (streamLaw (model.symbolLaw α)).real
      {z | Set.EqOn (model.unitAct (model.block n z)) (model.unitAct w) (Set.Icc 0 1)} =
      model.reference α n (model.output w) := by
  simp only [← model.unit_product_iff]
  exact map_probabilities n _

theorem unit_projection_upper : upperDimension projected ≤ 11/16 := by
  rw [projected_eq]
  exact projection_is_stationary.half_upper positive.le small.le upper

private theorem overlap_transfer (S : System)
    (h : ∃ u ∈ S.level 2, ∃ v ∈ S.level 2, u ≠ v ∧ S.output u = S.output v) :
    ∃ u ∈ S.level 2, ∃ v ∈ S.level 2, u ≠ v ∧
      Set.EqOn (S.unitAct u) (S.unitAct v) (Set.Icc 0 1) := by
  obtain ⟨u, hu, v, hv, hne, he⟩ := h
  exact ⟨u, hu, v, hv, hne, (S.unit_product_iff u v).mp he⟩

theorem unit_overlap :
    ∃ u ∈ model.level 2, ∃ v ∈ model.level 2, u ≠ v ∧
      Set.EqOn (model.unitAct u) (model.unitAct v) (Set.Icc 0 1) :=
  overlap_transfer model exact_overlap

theorem unit_symbols :
    Fintype.card model.Symbol = 106 ∧
    (∀ e : model.Symbol, ∃ p : ℚ, 0 < p ∧ (p : ℝ) = (model.symbolLaw α).real {e}) ∧
    (¬ ∃ x : ℝ, ∀ e ∈ model.alphabet, model.branch e x = x) ∧
    (∀ e f : Letter, Set.EqOn (model.branch e) (model.branch f) (Set.Icc 0 1) → e = f) := by
  have hr : ((1/2^61 : ℚ) : ℝ) = α := by norm_num [α]
  exact ⟨model.symbol_count.trans alphabet_size,
    model.positive_rational_mass positive small hr, model.no_fixed_point,
    fun _ _ => model.branch_injective separated⟩

theorem unit_branches (e : model.Symbol) :
    Set.MapsTo (model.branch e.val) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    (∃ u v : ℚ, model.branch e.val = fun x : ℝ => (u : ℝ) + (v : ℝ)*x) ∧
    (∀ x : ℝ, AnalyticAt ℝ (model.branch e.val) x ∧
      HasDerivAt (model.branch e.val) (model.factor e.val) x) ∧
    0 < model.factor e.val ∧ model.factor e.val ≤ 2/3 ∧ 1 ≤ 99 * model.factor e.val := by
  refine ⟨model.branch_stable e.property, model.branch_rational e.val,
    fun x => ⟨model.branch_analytic _ x, model.branch_derivative _ x⟩, ?_⟩
  have he := model.factor_bounds e.val
  rw [show (model.b : ℝ) = 99 by norm_num [model]] at he
  exact he

theorem unit_counterexample :
    upperDimension projected ≤ 11/16 ∧
    11/16 < sInf (model.strong α '' Set.Ioi 0) ∧
    11/16 < liminf (model.strong α) atTop ∧
    ∀ n : ℕ, 0 < n → IsGreatest (model.values α n) (model.strong α n) :=
  ⟨unit_projection_upper, floor_strict.trans_le infimum_floor, floor_strict.trans_le strong_liminf,
    fun _ hn => model.strong_maximum α hn⟩

end WeightedSpectrum.Affine.Example

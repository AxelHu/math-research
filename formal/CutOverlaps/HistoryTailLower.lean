import CutOverlaps.AngleCosts
import CutOverlaps.CellInfo
import CutOverlaps.SliceChain

/-! A lower estimate on every event can replace a tail integral
of the information deficit. All entropies retain the event mass. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Angles Components Phase
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Cells Ω} {a b c t β : ℝ} {E : Set Ω}

def Lower (μ : Measure Ω) (X Y : Cells Ω) (a b : ℝ) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → μ.real E * a ≤ entropy μ E X Y + b

theorem Lower.total (h : Lower μ X Y a b) : a ≤ entropy μ univ X Y + b := by
  simpa only [probReal_univ,one_mul] using h univ MeasurableSet.univ

omit [IsProbabilityMeasure μ] in
theorem Lower.mono (h : Lower μ X Y a b) {a' b' : ℝ} (lo : a' ≤ a) (hi : b ≤ b') :
    Lower μ X Y a' b' :=
  fun E mE => (mul_le_mul_of_nonneg_left lo measureReal_nonneg).trans
    ((h E mE).trans (add_le_add le_rfl hi))

theorem restricted (mE : MeasurableSet E) (X Y : Cells Ω) :
    (∫ x in E, score μ univ X Y x ∂μ) ≤ entropy μ E X Y + 1 := by
  have loss := split_loss μ mE X Y
  rw [entropy,setIntegral_univ,←integral_add_compl mE (score_integrable _ _ _ _)] at loss
  have outside := predict μ mE.compl MeasurableSet.univ (subset_univ _) X
    (show Y.refines Y from fun _ => Subset.rfl)
  linarith only [loss,outside]

theorem cost (mE : MeasurableSet E)
    (cap : ∀ x ∈ E, μ.real ((Y.pair X).atPoint x) ≤ tolerance a * μ.real (Y.atPoint x)) :
    μ.real E * a ≤ ∫ x in E, score μ univ X Y x ∂μ := by
  rw [←smul_eq_mul,←setIntegral_const]
  refine setIntegral_mono_ae_restrict (integrable_const _).integrableOn
    (score_integrable μ univ X Y).integrableOn ?_
  filter_upwards [ae_restrict_mem mE,ae_restrict_of_ae (live_ae μ (Y.pair X))] with x hx h
  have sub : μ.real ((Y.pair X).atPoint x) ≤ μ.real (Y.atPoint x) :=
    measureReal_mono inter_subset_left
  simp only [score,pointCost,univ_inter]
  rw [le_sub_iff_add_le,←bits_shift _ (h.trans_le sub)]
  exact bits_mono h (cap x hx)

theorem lower_of_cap
    (cap : ∀ x, μ.real ((Z.pair X).atPoint x) ≤ tolerance a * μ.real (Z.atPoint x))
    (price : entropy μ univ Y Z ≤ c) : Lower μ X Y a (c+1) := by
  intro E mE
  have base := (cost (Y := Z) (X := X) mE (fun x _ => cap x)).trans
    (restricted mE X Z)
  have top := entropy_mono μ mE X (Z.snd Y)
  have low := entropy_nonneg μ mE Y (Z.pair X)
  have spend := (slice_le μ mE Y Z).trans price
  linarith only [base,top,low,spend,balance μ E X Z Y]

theorem Lower.large (low : Lower μ X Y a b) (high : entropy μ univ X Y ≤ c)
    (gap : a < t) (room : c+b-a ≤ β/2*(t-a)) :
    1-β/2 ≤ μ.real (heavy μ X Y t) := by
  have m := heavy_measurable μ X Y t
  have light := cost (μ := μ) (X := X) (Y := Y) (a := t) m.compl (fun _ h => not_lt.mp h)
  rw [probReal_compl_eq_one_sub m] at light
  have paid := predict μ m MeasurableSet.univ (subset_univ _) X
    (show Y.refines Y from fun _ => Subset.rfl)
  rw [entropy,setIntegral_univ,←integral_add_compl m (score_integrable _ _ _ _)] at high
  apply le_of_mul_le_mul_right _ (sub_pos.mpr gap)
  linarith only [light,low _ m,paid,high,room]

theorem Lower.chain {d : ℝ} (first : Lower μ Y Z a b) (last : Lower μ X Y c d)
    (xy : X.refines Y) (yz : Y.refines Z) : Lower μ X Z (a+c) (b+d) := by
  intro E mE
  have h := slice_chain μ mE Y X Z
  rw [Cells.pair_comm Y,absorbed xy,Cells.pair_comm Z,absorbed yz] at h
  linarith only [h,first E mE,last E mE]

end CutOverlaps.History.Tail

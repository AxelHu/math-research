import ObservedBands.ShiftEnergy.Weight

/-! Maximal transform over a compact set of shifts. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {f : V → ℂ} {E : Set V}

def height (ν : Measure V) (E : Set V) (f : V → ℂ) (ξ : V) :=
  sSup ((fun v => ‖transform ν f (ξ+v)‖) '' E)

theorem height_continuous (hf : Good ν f) (hc : IsCompact E) :
    Continuous (height ν E f) := by
  apply hc.continuous_sSup (f:=fun ξ v => ‖transform ν f (ξ+v)‖)
  exact (hf.continuous.comp (continuous_fst.add continuous_snd)).norm

omit [BorelSpace V] in
theorem height_le (hf : Good ν f) (he : E.Nonempty) (ξ : V) :
    height ν E f ξ ≤ ν.real Set.univ := by
  apply csSup_le (he.image _)
  rintro _ ⟨x,_,rfl⟩
  exact hf.uniform _

omit [BorelSpace V] in
theorem le_height (hf : Good ν f) (ξ : V) {v : V} (hv : v∈E) :
    ‖transform ν f (ξ+v)‖ ≤ height ν E f ξ := by
  refine le_csSup ?_ ⟨v,hv,rfl⟩
  exact ⟨ν.real Set.univ,by rintro _ ⟨x,_,rfl⟩; exact hf.uniform _⟩

omit [BorelSpace V] in
theorem height_nonneg (hf : Good ν f) (he : E.Nonempty) (ξ : V) : 0≤height ν E f ξ :=
  (norm_nonneg _).trans (le_height hf ξ he.some_mem)

theorem height_attained (hf : Good ν f) (hc : IsCompact E) (he : E.Nonempty) (ξ : V) :
    ∃ v∈E, height ν E f ξ=‖transform ν f (ξ+v)‖ := by
  have hh : Continuous (fun v => ‖transform ν f (ξ+v)‖) :=
    (hf.continuous.comp (continuous_const.add continuous_id)).norm
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn he hh.continuousOn
  refine ⟨v,hv,le_antisymm ?_ (le_height hf ξ hv)⟩
  apply csSup_le (he.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact hmax hx

end ShiftEnergy

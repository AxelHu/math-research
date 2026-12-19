import PeakFlat.MeshMaxMass
import PeakFlat.FourierGaugeTranslation

/-! Exact finite overlap for a translate of the half-open mesh.
The extra address in each coordinate is a single carry, also on the
boundary of a box. -/

noncomputable section
namespace PeakBridge.Grid
open MeasureTheory Measure Finset PeakFlat.EuclideanGrid PeakFlat.FourierGaugeTranslation
  PeakFlat.MeshMaxMass

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

abbrev Carry (V : Type*) [AddCommGroup V] [Module ℝ V] := Ind V → Fin 2

def count (V : Type*) [AddCommGroup V] [Module ℝ V] : ℝ := Fintype.card (Carry V)

theorem count_pos (V : Type*) [AddCommGroup V] [Module ℝ V] : 0 < count V :=
  Nat.cast_pos.mpr Fintype.card_pos

def shift (r : ℝ) (c : V) (e : Carry V) (z : Addr V) : Addr V :=
  z + idx r c + fun i => ((e i).val:ℤ)

omit [MeasurableSpace V] [BorelSpace V] in
theorem shift_injective (r : ℝ) (c : V) (e : Carry V) : Function.Injective (shift r c e) :=
  fun _ _ h => add_right_cancel (add_right_cancel h)

theorem carry_exists (x y : ℝ) :
    ∃ e : Fin 2, ⌊x+y⌋=⌊x⌋+⌊y⌋+(e.val:ℤ) := by
  have h₁ : ⌊x⌋+⌊y⌋ ≤ ⌊x+y⌋ := by
    rw [Int.le_floor,Int.cast_add]
    exact add_le_add (Int.floor_le x) (Int.floor_le y)
  have h₂ : ⌊x+y⌋ < ⌊x⌋+⌊y⌋+2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one x,Int.lt_floor_add_one y]
  by_cases he : ⌊x+y⌋=⌊x⌋+⌊y⌋
  · exact ⟨0,by simpa using he⟩
  · exact ⟨1,by norm_num; omega⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem shift_idx (r : ℝ) (x c : V) : ∃ e : Carry V, idx r (x+c)=shift r c e (idx r x) := by
  choose e he using fun i => carry_exists (coord x i/r) (coord c i/r)
  refine ⟨e,?_⟩
  funext i
  have h : coord (x+c) i = coord x i+coord c i := by
    unfold coord
    rw [map_add]
    rfl
  change ⌊coord (x+c) i/r⌋ = ⌊coord x i/r⌋ + ⌊coord c i/r⌋ + (e i).val
  rw [h,add_div,he]

omit [MeasurableSpace V] [BorelSpace V] in
theorem shift_mesh {r : ℝ} (hr : 0<r) (c : V) {x : V} {z : Addr V} (hx : x∈mesh r z) :
    ∃ e : Carry V, x+c ∈ mesh r (shift r c e z) := by
  obtain ⟨e,he⟩ := shift_idx r x c
  rw [idx_eq_of_mesh hr hx] at he
  exact ⟨e,he ▸ mesh_contains_idx hr (x+c)⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem translate_apply (ν : Measure V) (c : V) (U : Set V) :
    translate ν c U = ν ((fun x => x+c) ⁻¹' U) :=
  (MeasurableEquiv.addRight c).measurableEmbedding.map_apply ν U

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem translate_probability (ν : Measure V) [IsProbabilityMeasure ν] (c : V) :
    IsProbabilityMeasure (translate ν c) :=
  Measure.isProbabilityMeasure_map (show Measurable (fun x : V=> x+c) by fun_prop).aemeasurable

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem translate_cancel (ν : Measure V) (c : V) : translate (translate ν c) (-c)=ν := by
  ext U _
  rw [translate_apply,translate_apply]
  simp [Set.preimage_preimage]

theorem mass_le_neighbors (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {r : ℝ}
    (hr : 0<r) (z : Addr V) :
    ν.real (mesh r z) ≤ ∑ e : Carry V, (translate ν c).real (mesh r (shift r c e z)) := by
  let f (e : Carry V) := (fun x => x+c) ⁻¹' mesh r (shift r c e z)
  have h : mesh r z ⊆ ⋃ e, f e := fun _ hx => Set.mem_iUnion.mpr (shift_mesh hr c hx)
  calc
    _ ≤ ∑ e, ν.real (f e) := (measureReal_mono h).trans (measureReal_iUnion_fintype_le _)
    _ = _ := by simp only [measureReal_def,translate_apply,f]

theorem max_bound (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {r : ℝ} (hr : 0<r) :
    maxMass ν r ≤ count V * maxMass (translate ν c) r := by
  letI := translate_probability ν c
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  refine (mass_le_neighbors ν c hr z).trans ?_
  simpa only [nsmul_eq_mul,card_univ,count] using
    (sum_le_card_nsmul univ (fun e => (translate ν c).real (mesh r (shift r c e z))) _
      (fun e _ => mass_le_max_mass (translate ν c) r (shift r c e z)))

end PeakBridge.Grid

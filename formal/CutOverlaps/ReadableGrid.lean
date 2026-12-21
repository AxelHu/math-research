import CutOverlaps.ObservationFloor

/-! Recovery of any fixed finite history from an output grid
at a strict super-Lyapunov slope. No condition on the grid
boundary or on the mass of a fixed cylinder is needed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem grid_history {L : ℕ → ℕ} {a : ℝ} (above : s.lyapunov p < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n) (m : ℕ) (R : Cells I) :
    Readable p (fun n => s.coding.cell 0 (L n))
      ((Grid.past A m).pair ((s.observed s.on_core).read R)) := by
  intro ε he
  let Y := s.observed s.on_core
  obtain ⟨E,mE,price,r₀,pos,recover⟩ := trim_reading (p.law.map Y.value) R he
  let B := Y.value ⁻¹' E
  have mB : MeasurableSet B := mE.preimage Y.measurable
  have small : p.law.real Bᶜ ≤ ε := by
    unfold B
    rw [←preimage_compl,measureReal_def,←Measure.map_apply Y.measurable mE.compl]
    exact price
  obtain ⟨j,pay⟩ := (TestGeometry.mesh_eventually (a := 2*d.maximum) (half_pos pos)).exists
  let G := fun n i => {x : Path A | m ≤ i ∧ shift i x ∈ B ∧
    Drift.total (shift 1) s.speed i x + j ≤ L n}
  refine ⟨B,mB,small,G,?_,?_⟩
  · intro n i _ x hx y hy
    have w : y ∈ (Grid.moved (Grid.past A i) i).atPoint x := by
      rw [Chunk.at_start]
      exact hy.2.2
    refine ⟨Grid.past_refines hx.1 (shift i x) w,?_⟩
    exact recover _ hx.2.1 _ hy.1.2.1 (s.recover_at d live sub
      (j := j) le_rfl hx.2.2 (pay.trans_lt (half_lt_self pos)) ⟨hy.2.2,hy.2.1⟩)
  obtain ⟨b,high,low⟩ := exists_between above
  have nn (x : Path A) : 0 ≤ s.speed x :=
    (bits_nonneg d.small.1.le d.small.2.le).trans (s.speed_range d live sub x).1
  have drift := Drift.point_upper (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p) nn high
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((j:ℝ)/(a-b)))
  have ha := (s.lyapunov_positive d live sub p).trans above
  obtain ⟨N,all⟩ := eventually_atTop.1 fine
  filter_upwards [drift] with x hx
  filter_upwards [hx,big,eventually_ge_atTop N,eventually_ge_atTop m]
    with i bound slack important read
  intro n hi hit
  refine ⟨read,hit,?_⟩
  have room := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) ha.le
  linarith only [bound,(div_le_iff₀ (sub_pos.mpr low)).mp slack,room,all n (by omega)]

end CutOverlaps.Phase.Presentation

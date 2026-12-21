import CutOverlaps.PointTests
import CutOverlaps.DecisionAtoms

/-! Component cuts can be oriented after conditioning. The
coordinate predicate is read from the word and continuation,
so its two sides are measurable even for an arbitrary code. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Decision
open Components

variable {Ω I M : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [PseudoMetricSpace M] {P : Cells Ω}
    {D U : Set Ω} {code : Ω → I} {x : I → M} {k : ℕ}

theorem Stable.measurable (s : Stable P D) : MeasurableSet D := by
  let t := P.parts.filter (fun V => V ⊆ D)
  have e : D = ⋃ V ∈ t, V := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion₂.mpr ⟨P.atPoint z,Finset.mem_filter.mpr
        ⟨P.finite.mem_toFinset.mpr (mem_range_self z),s z hz⟩,P.mem z⟩
    · intro hz
      obtain ⟨V,hV,h⟩ := mem_iUnion₂.mp hz
      exact (Finset.mem_filter.mp hV).2 h
  rw [e]
  exact t.measurableSet_biUnion (fun _ h => P.part_meas (Finset.mem_filter.mp h).1)

def Indexing (P : Cells Ω) (code : Ω → I) :=
  ∀ z y, y ∈ P.atPoint z → code y = code z

omit [Fintype I] [Nonempty I] in
theorem Indexing.side (h : Indexing P code) (B : Set I) :
    MeasurableSet (code ⁻¹' B) :=
  Stable.measurable (P := P) (fun z hz y hy => by
    change code y ∈ B
    rw [h z y hy]
    exact hz)

omit [Fintype I] [Nonempty I] in
theorem Indexing.read (h : Indexing P code) (B : Set I) :
    P.refines (Cells.flag (code ⁻¹' B) (h.side B)) := by
  apply (flag_iff _).mpr
  intro z y hy
  simp only [mem_preimage,h z y hy]

theorem orient (μ : Measure Ω) [IsFiniteMeasure μ] (mD : MeasurableSet D)
    (h : Indexing P code) (miss : ¬ spans x (code '' U) (k+1)) :
    ∃ B : Set I, 2 * μ.real (D ∩ (code ⁻¹' B)) ≤ μ.real D ∧
      (∃ z ∈ U, code z ∈ B) ∧
      ∀ i ∈ B, ∀ j ∈ Bᶜ, mesh I k < dist (x i) (x j) := by
  obtain ⟨B,⟨i,hi⟩,⟨j,hj⟩,far⟩ := metric_cut miss
  by_cases low : 2 * μ.real (D ∩ (code ⁻¹' B)) ≤ μ.real D
  · obtain ⟨z,hz,rfl⟩ := hi.1
    exact ⟨B,low,⟨z,hz,hi.2⟩,far⟩
  obtain ⟨z,hz,rfl⟩ := hj.1
  refine ⟨Bᶜ,?_,⟨z,hz,hj.2⟩,?_⟩
  · rw [preimage_compl]
    linarith only [low,Cells.cut_mass μ mD (h.side B)]
  intro u hu v hv
  rw [compl_compl] at hv
  rw [dist_comm]
  exact far v hv u hu

end CutOverlaps.Decision

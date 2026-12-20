import ConditionalPowers.OriginalReturnPlane

/-! The score of an admissible return family is the actual infimum
of the derivative rank plus the projected dimensions. Exact local
dimension of the projected return laws is the external measure input. -/

noncomputable section
open Set Real MeasureTheory Metric Filter Topology
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation FibreMeasure

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Sources F}

def whole (S : Sources F) : S.Test where
  V _ := ⊤
  inv _ _ _ _ _ := Submodule.mem_top

namespace Axes
variable (A : S.Axes)

def Exact : Prop :=
  ∀ B : S.Family S.labels, S.Admissible B → ∀ i,
    ∀ V : Submodule ℝ (Space (S.arm i)), Preserved (S.arm i) V →
      ∃ d, exactLocal (A.projected B i V) d

def dimension (B : S.Family S.labels) (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :=
  sInf {d | exactLocal (A.projected B i V) d}

instance probability (B : S.Family S.labels) (i : S.I) (V : Submodule ℝ (Space (S.arm i))) :
    IsProbabilityMeasure (A.projected B i V) :=
  Measure.isProbabilityMeasure_map
    ((A.Q i V).continuous.comp
      (address_continuous (n := B.size i) (m := 0) (B.word i))).measurable.aemeasurable

theorem dimension_eq (B : S.Family S.labels) (i : S.I) (V : Submodule ℝ (Space (S.arm i)))
    {d : ℝ} (ed : exactLocal (A.projected B i V) d) : A.dimension B i V = d := by
  have single : {a | exactLocal (A.projected B i V) a} = {d} := by
    ext a
    constructor
    · intro ha
      change exactLocal (A.projected B i V) a at ha
      obtain ⟨x,hx,hx'⟩ := (ha.and ed).exists
      exact tendsto_nhds_unique hx hx'
    · rintro (rfl : a = d)
      exact ed
  rw [dimension,single,csInf_singleton]

theorem measured (exactness : A.Exact) {B : S.Family S.labels} (ok : S.Admissible B)
    (P : S.Test) (i : S.I) :
    exactLocal (A.projected B i (P.V i)) (A.dimension B i (P.V i)) := by
  obtain ⟨d,hd⟩ := exactness B ok i (P.V i) (P.inv i)
  rwa [A.dimension_eq B i (P.V i) hd]

theorem whole_zero (B : S.Family S.labels) (i : S.I) :
    A.dimension B i ⊤ = 0 := by
  apply A.dimension_eq
  have zero : A.Q i ⊤ ∘ address (B.word i) = fun _ => 0 := by
    funext z
    exact (A.bounds i ⊤).vanishes _ Submodule.mem_top
  rw [projected,zero,Measure.map_const,measure_univ,one_smul]
  rw [exactLocal,ae_dirac_eq,Filter.eventually_pure]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  simp [localSlope,measureReal_def,mem_ball,pos]

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources

import ChainOptima.Obstruction.Basis

/-! The coordinates for singletons are also the coordinates for masses
of arbitrary sets. Moving the two possible negative terms to the left
allows the entire proof to stay in finite positive measures. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped NNReal

def ca (E : Set Node) := (basis 0).real E
def cb (E : Set Node) := (basis 2).real E - (basis 0).real E - (basis 1).real E
def cc (E : Set Node) := (basis 1).real E

variable {μ : Measure Node} [IsFiniteMeasure μ] {a b c : ℝ}

omit [IsFiniteMeasure μ] in
theorem Realizes.single (h : Realizes μ a b c) (x : Node) :
    μ.real {x} = a * ca {x} + b * cb {x} + c * cc {x} := by
  have he := (h x).trans (combine_coords a b c x).symm
  rw [combine,Fin.sum_univ_three] at he
  change μ.real {x} = (a-b) * (basis 0).real {x} + (c-b) * (basis 1).real {x} +
    b * (basis 2).real {x} at he
  rw [he,ca,cb,cc]
  ring

theorem Realizes.mass (h : Realizes μ a b c) (E : Set Node) :
    μ.real E = a * ca E + b * cb E + c * cc E := by
  let A : ℝ≥0 := ⟨a,h.legal.root_nonneg⟩
  let B : ℝ≥0 := ⟨b,h.legal.spine_nonneg⟩
  let C : ℝ≥0 := ⟨c,h.legal.leaf_nonneg⟩
  let ν := μ + B • basis 0 + B • basis 1
  let χ := A • basis 0 + C • basis 1 + B • basis 2
  have ha (S : Set Node) : ν.real S = χ.real S ↔
      μ.real S = a * ca S + b * cb S + c * cc S := by
    unfold ν χ
    rw [measureReal_add_apply,measureReal_add_apply,measureReal_add_apply,measureReal_add_apply]
    simp only [measureReal_nnreal_smul_apply,A,B,C,NNReal.coe_mk,ca,cb,cc]
    constructor <;> intro hh <;> linarith only [hh]
  apply (ha E).mp
  have he : ν = χ := ext_iff_measureReal_singleton.mpr fun x => (ha {x}).mpr (h.single x)
  rw [he]

theorem sample_distance (n : ℕ) :
    chainDistance (sample n) = ca Set.univ + u n * cb Set.univ + u n ^ 2 * cc Set.univ -
      peak (u n) := by
  rw [(sample_realizes n).value,(sample_realizes n).mass,one_mul]

end ChainOptima.Obstruction

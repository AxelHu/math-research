import ChainOptima.Positive.Plane

/-! A finite list for the optimal value and a common finite set for
all optimal positive cores are equivalent in dimension at most three.
Through dimension two every prescribed margin is available. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    (C : Family E α)

def finiteValue : Prop := ∃ (n : ℕ) (g : Fin n → E →ₗ[ℝ] ℝ), C.formula g

def uniformMargin : Prop := ∃ (L : ℝ), 1 < L ∧
  ∃ F : Finset α, ∀ p ∈ C.cone, Margin F L (C.law p)

theorem margin_cores (hm : C.uniformMargin) : C.boundedCores C.cone := by
  obtain ⟨L,hl,F,hF⟩ := hm
  exact ⟨F,fun p hp _ ht => ((hF p hp).captures hl).support hl ht⟩

variable [FiniteDimensional ℝ E]

theorem cores_value (hb : C.boundedCores C.cone) : C.finiteValue := by
  obtain ⟨F,hf⟩ := hb
  let G := coreCandidates F
  let e := Fintype.equivFin G
  refine ⟨Fintype.card G,(C.formula_iff_list _).mpr ⟨fun i => (e.symm i).1,?_,?_⟩⟩
  · intro i
    exact (mem_coreCandidates.mp (e.symm i).2).1
  intro p hp
  obtain ⟨T,ht⟩ := C.attained hp
  have hl := (positiveCore_mem (w := atom (C.law p)) ht.1).1
  let U : G := ⟨positiveCore (atom (C.law p)) T,
    mem_coreCandidates.mpr ⟨hl,hf p hp T ht⟩⟩
  refine ⟨e U,?_⟩
  change BestChain (C.law p) (e.symm (e U)).1
  rw [Equiv.symm_apply_apply]
  refine ⟨hl,?_⟩
  change (C.law p).real (positiveCore (atom (C.law p)) T : Set α)ᶜ = _
  rw [← ht.2,outside_atoms,outside_atoms,positiveCore_sum (atom_nonneg _)]

theorem three_iff (hd : finrank ℝ E ≤ 3) (hcl : IsClosed C.cone) :
    C.finiteValue ↔ C.boundedCores C.cone := by
  refine ⟨?_,C.cores_value⟩
  rintro ⟨_,_,hg⟩
  exact C.formula_cores hd hcl hg

theorem plane_all (hd : finrank ℝ E ≤ 2) (hcl : IsClosed C.cone) :
    C.uniformMargin ∧ C.boundedCores C.cone ∧ C.finiteValue := by
  have hm : C.uniformMargin := ⟨2,one_lt_two,C.plane_margin hd hcl one_lt_two⟩
  exact ⟨hm,C.margin_cores hm,C.cores_value (C.margin_cores hm)⟩

end ChainOptima.Positive.Family

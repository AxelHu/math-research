import MovingExceptions.Submersion

/-! Simultaneous pin equations. The chosen parameters are shared
between all equations. Every omitted pin enters only its own block.
Surjectivity of the separate vertical derivatives forces the sum of
the codimensions, with a different system of equations at each point. -/
noncomputable section
namespace MovingExceptions.Pins
open Module Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {I : Type*} [Fintype I]

def selectPin (i : I) : (X × (I → E)) →L[ℝ] X × E :=
  (ContinuousLinearMap.fst ℝ X (I → E)).prod
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (I → E)))

def vertical (D : (X × E) →L[ℝ] F) : E →L[ℝ] F :=
  D.comp (ContinuousLinearMap.inr ℝ X E)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X] [Fintype I] in
theorem block_surjective (D : I → (X × E) →L[ℝ] F)
    (hs : ∀ i, Function.Surjective (vertical (D i))) :
    Function.Surjective (ContinuousLinearMap.pi (fun i => (D i).comp (selectPin i))) := by
  intro y
  choose v hv using fun i => hs i (y i)
  exact ⟨(0,v),funext hv⟩

theorem dimH_blocks (S : Set (X × (I → E)))
    (h : ∀ x ∈ S, ∃ (g : I → (X × E) → F) (D : I → (X × E) →L[ℝ] F),
      (∀ i, HasStrictFDerivAt (g i) (D i) (x.1,x.2 i)) ∧
      (∀ i, Function.Surjective (vertical (D i))) ∧
      ∀ᶠ y in 𝓝[S] x, ∀ i, g i (y.1,y.2 i) = g i (x.1,x.2 i)) :
    dimH S ≤ ↑(finrank ℝ (X × (I → E)) - Fintype.card I * finrank ℝ F) := by
  have hn : finrank ℝ (I → F) = Fintype.card I * finrank ℝ F := by
    rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← hn]
  apply dimH_of_local_equations (F := I → F)
  intro x hx
  obtain ⟨g,D,hg,hs,he⟩ := h x hx
  let f : X × (I → E) → I → F := fun y i => g i (selectPin i y)
  refine ⟨f,_,?_,block_surjective D hs,he.mono (fun _ h' => funext h')⟩
  exact hasStrictFDerivAt_pi.mpr fun i =>
    (hg i).comp x (selectPin (X := X) (E := E) i).hasStrictFDerivAt

end MovingExceptions.Pins

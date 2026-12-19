import ConditionalPowers.StrictNeighborhood
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
noncomputable section
open Set Topology
namespace ConditionalPowers.MovingStrictDirections
variable {X Θ : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Θ] [CompactSpace Θ]

omit [LocallyCompactSpace X] in
/-- Only directions satisfying the CLOSED incidence relation matter.
In particular this does not require a continuous choice of a basis in
each moving kernel, or strictness in the row space itself. -/
theorem margin (K : Set X) (hK : IsCompact K) (F : Set (X×Θ)) (hF : IsClosed F)
    (J : X×Θ→ℝ) (hJ : LowerSemicontinuous J) (k : ℝ)
    (hgood : ∀ z∈F,z.1∈K → k<J z) :
    ∃ δ : ℝ,0<δ ∧ ∃ U : Set X,IsOpen U ∧ K⊆U ∧ ∀ z∈F,z.1∈U → k+δ<J z := by
  classical
  let C : Set (X×Θ) := (K ×ˢ univ)∩F
  have hc : IsCompact C := (hK.prod isCompact_univ).inter_right hF
  have hm : ∃ δ : ℝ,0<δ ∧ ∀ z∈C,k+δ<J z := by
    by_cases he : C.Nonempty
    · obtain ⟨z,hz,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn he hc (hJ.lowerSemicontinuousOn C)
      have hg := hgood z hz.2 hz.1.1
      refine ⟨(J z-k)/2,by linarith,fun y hy=>?_⟩
      exact lt_of_lt_of_le (by linarith) (isMinOn_iff.mp hmin _ hy)
    · exact ⟨1,by norm_num,fun z hz=>False.elim (he ⟨z,hz⟩)⟩
  obtain ⟨δ,hδ,h⟩ := hm
  let bad : Set (X×Θ) := F∩(J ⁻¹' Ioi (k+δ))ᶜ
  refine ⟨δ,hδ,(Prod.fst '' bad)ᶜ,
    (isClosedMap_fst_of_compactSpace _ (hF.inter (hJ.isOpen_preimage _).isClosed_compl)).isOpen_compl,?_,?_⟩
  · intro x hx hb
    obtain ⟨z,hz,rfl⟩ := hb
    exact hz.2 (h z ⟨⟨hx,mem_univ _⟩,hz.1⟩)
  · intro z hz hx
    by_contra hn
    exact hx ⟨z,⟨hz,hn⟩,rfl⟩

/-- Choose the strict margin, then the neighborhood fixing the source
power, then a smaller neighborhood for its tail loss. -/
theorem windows (K : Set X) (hK : IsCompact K) (F : Set (X×Θ)) (hF : IsClosed F)
    (J : X×Θ→ℝ) (hJ : LowerSemicontinuous J) (D : X→ℝ) (hD : LowerSemicontinuous D) (k : ℝ)
    (hgood : ∀ z∈F,z.1∈K → k<J z) (hfull : ∀ x∈K,D x=k) :
    ∃ δ : ℝ,0<δ ∧ ∀ ε : ℝ,0<ε → ∃ L : Set X,IsCompact L ∧ K⊆interior L ∧
      (∀ x∈L,k-ε<D x) ∧ (∀ z∈F,z.1∈L → k+δ<J z) ∧
      ∀ β : ℝ,0<β → ∃ S : Set X,IsCompact S ∧ K⊆interior S ∧ S⊆L ∧
        ∀ x∈S,k-β/2<D x := by
  obtain ⟨δ,hδ,U,hU,hKU,hJ'⟩ := margin K hK F hF J hJ k hgood
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  have hsub : K⊆U∩D ⁻¹' Ioi (k-ε) := fun x hx=>⟨hKU hx,by
    change k-ε<D x;rw [hfull x hx];linarith⟩
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK (hU.inter (hD.isOpen_preimage _)) hsub
  refine ⟨L,hL,hKL,fun x hx=>(hLU hx).2,fun z hz hu=>hJ' z hz (hLU hu).1,?_⟩
  intro β hβ
  have ha : K⊆interior L∩D ⁻¹' Ioi (k-β/2) := fun x hx=>⟨hKL hx,by
    change k-β/2<D x;rw [hfull x hx];linarith⟩
  obtain ⟨S,hS,hKS,hSL⟩ := exists_compact_between hK (isOpen_interior.inter (hD.isOpen_preimage _)) ha
  exact ⟨S,hS,hKS,fun _ hx=>interior_subset (hSL hx).1,fun _ hx=>(hSL hx).2⟩

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Specialization of the closed incidence relation to actual surjective
centers and their transverse unit rows (identified with unit vectors). -/
theorem closed_kernel :
    IsClosed {z:(E→L[ℝ]V)×Metric.sphere (0:E) 1 | z.1 z.2.val=0} :=
  isClosed_eq (continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd)) continuous_const

#print axioms windows
#print axioms closed_kernel
end ConditionalPowers.MovingStrictDirections

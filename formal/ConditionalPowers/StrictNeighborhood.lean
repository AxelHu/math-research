import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic
noncomputable section
open Set Topology
namespace ConditionalPowers.StrictNeighborhood
variable {X Θ : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Θ] [CompactSpace Θ]

/-- Uniform compact neighborhood of a compact family of strict projections.
The joint strictness margin is chosen first. One may choose the source
flattening exponent using that margin, and only afterwards shrink for the
small tail loss. Here Θ is the compact transverse unit sphere in a chart. -/
theorem ordered (K : Set X) (hK : IsCompact K) (J : X×Θ→ℝ) (hJ : LowerSemicontinuous J)
    (D : X→ℝ) (hD : LowerSemicontinuous D) (k : ℝ)
    (hstrict : ∀ x∈K,∀ θ,k<J (x,θ)) (hfull : ∀ x∈K,D x=k) :
    ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ,0<ε →
      ∃ L : Set X,IsCompact L ∧ K⊆interior L ∧
        (∀ x∈L,k-ε<D x ∧ ∀ θ,k+δ<J (x,θ)) ∧
        ∀ β : ℝ,0<β → ∃ S : Set X,IsCompact S ∧ K⊆interior S ∧ S⊆L ∧
          ∀ x∈S,k-β/2<D x := by
  classical
  let C : Set (X×Θ) := K ×ˢ univ
  have hc : IsCompact C := hK.prod isCompact_univ
  have margin : ∃ δ : ℝ,0<δ ∧ ∀ z∈C,k+δ<J z := by
    by_cases he : C.Nonempty
    · obtain ⟨z,hz,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn he hc (hJ.lowerSemicontinuousOn C)
      have hg := hstrict z.1 hz.1 z.2
      refine ⟨(J z-k)/2,by linarith,fun y hy=>?_⟩
      exact lt_of_lt_of_le (by linarith) (isMinOn_iff.mp hmin _ hy)
    · exact ⟨1,by norm_num,fun z hz=>False.elim (he ⟨z,hz⟩)⟩
  obtain ⟨δ,hδ,hj⟩ := margin
  let U : Set X := (Prod.fst '' (J ⁻¹' Ioi (k+δ))ᶜ)ᶜ
  have ho : IsOpen U := (isClosedMap_fst_of_compactSpace _ (hJ.isOpen_preimage _).isClosed_compl).isOpen_compl
  have thin (x : X) : x∈U ↔ ∀ θ,k+δ<J (x,θ) := by
    constructor
    · intro hx θ
      by_contra hn
      exact hx ⟨(x,θ),hn,rfl⟩
    · intro h hx
      obtain ⟨⟨z,θ⟩,hz,he⟩ := hx
      subst x
      exact hz (h θ)
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  have hsub : K⊆U∩D ⁻¹' Ioi (k-ε) := fun x hx=>⟨(thin x).mpr (fun θ=>hj _ ⟨hx,mem_univ θ⟩),by
    change k-ε<D x
    rw [hfull x hx]
    linarith⟩
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK (ho.inter (hD.isOpen_preimage _)) hsub
  refine ⟨L,hL,hKL,fun x hx=>⟨(hLU hx).2,(thin _).mp (hLU hx).1⟩,?_⟩
  intro β hβ
  have hS : K⊆interior L ∩ D ⁻¹' Ioi (k-β/2) := fun x hx=>⟨hKL hx,by
    change k-β/2<D x
    rw [hfull x hx]
    linarith⟩
  obtain ⟨S,hS',hKS,hSL⟩ := exists_compact_between hK (isOpen_interior.inter (hD.isOpen_preimage _)) hS
  exact ⟨S,hS',hKS,fun x hx=>interior_subset (hSL hx).1,fun x hx=>(hSL hx).2⟩

#print axioms ordered
end ConditionalPowers.StrictNeighborhood

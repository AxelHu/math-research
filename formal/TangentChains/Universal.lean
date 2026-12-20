import TangentChains.SpineModel

/-! Stability is equivalent to the finite-coverage conclusion for all
gapped models. It suffices to test the sizes of the positive cores
for injective models on the one fixed countable order of #197. -/

noncomputable section
namespace TangentChains

open ChainOptima ChainOptima.Positive ChainOptima.Obstruction
open MeasureTheory SharpChain.Sample

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {K : Set E} (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)

def BoundedSizes {α : Type*} [MeasurableSpace α] [PartialOrder α] (C : Family E α) : Prop :=
  ∃ n : ℕ, ∀ p ∈ C.cone, ∀ T, BestChain (C.law p) T →
    (positiveCore (atom (C.law p)) T).card ≤ n

def AllCovered (K : Set E) (ι : Type*) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α), C.cone = K → ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → C.boundedCores C.cone

def AllBounded (K : Set E) (ι : Type*) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (C : Family E α), C.cone = K → ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → BoundedSizes C

def OnOneOrder (K : Set E) (ι : Type*) : Prop :=
  ∀ (C : Family E Node), C.cone = K → Function.Injective (fun p => fun x => C.mass {x} p) →
    ∀ g : ι → E →ₗ[ℝ] ℝ, C.formula g → BoundedSizes C

include hc hk in
theorem instability_example (hs : ¬StableFor K ι) :
    ∃ (C : Family E Node) (g : ι → E →ₗ[ℝ] ℝ), C.cone = K ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law K ∧
      C.formula g ∧ ¬C.boundedCores C.cone ∧ ¬BoundedSizes C := by
  unfold StableFor at hs
  push Not at hs
  obtain ⟨F,R,hm,hn,hs⟩ := hs
  obtain ⟨w⟩ := witness_of_unstable hn hs
  obtain ⟨b⟩ := tests_exist hc w hm
  refine ⟨b.model hc hk,_,rfl,b.injective hc hk,b.injective_law hc hk,
    b.model_formula hc hk hm,b.no_cover hc hk,?_⟩
  rintro ⟨N,hN⟩
  obtain ⟨p,hp,T,ht,hn⟩ := b.unbounded hc hk N
  exact hn.not_ge (hN p hp T ht)

include hk in
omit [Finite ι] in
theorem stable_all (hs : StableFor K ι) : AllCovered K ι := by
  intro α _ _ _ C he g hg
  subst K
  exact stable_coverage C hk hs hg

omit [Finite ι] in
theorem all_iff_sizes : AllCovered K ι ↔ AllBounded K ι := by
  constructor
  · intro h α _ _ _ C he g hg
    exact (family_coverage C (Set.Subset.refl _)).mp (h α C he g hg)
  intro h α _ _ _ C he g hg
  exact (family_coverage C (Set.Subset.refl _)).mpr (h α C he g hg)

include hc hk in
theorem stable_iff_one_order : StableFor K ι ↔ OnOneOrder K ι := by
  constructor
  · exact fun hs C he _ g hg => all_iff_sizes.mp (stable_all hk hs) Node C he g hg
  intro h
  by_contra hn
  obtain ⟨C,g,he,hi,_,hg,_,hu⟩ := instability_example hc hk hn
  exact hu (h C he hi g hg)

include hc hk in
theorem stable_iff_all : StableFor K ι ↔ AllCovered K ι :=
  ⟨stable_all hk,fun ha => (stable_iff_one_order hc hk).mpr
    (fun C he _ g hg => all_iff_sizes.mp ha Node C he g hg)⟩

include hc hk in
theorem stable_iff_sizes : StableFor K ι ↔ AllBounded K ι :=
  (stable_iff_all hc hk).trans all_iff_sizes

end TangentChains

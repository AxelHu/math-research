import ExposureLength.RadialCriterion

/-! A simultaneous cut by every separating form. Separation of
the difference cone gives a primal description of the same step. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

def minusCone (X C : Set E) : Set E :=
  {z | ∃ x ∈ X, ∃ y ∈ C, z = x-y}

def allowed (X C : Set E) : Set (E →ₗ[ℝ] ℝ) :=
  {u | u ∈ DualPos C ∧ ∀ x ∈ X, u x ≤ 0}

def step (X C : Set E) : Set E :=
  {z | z ∈ C ∧ ∀ u ∈ allowed X C, u z = 0}

theorem minus_region (hx : Region X) (hc : Region C) : Region (minusCone X C) := by
  refine ⟨⟨0,hx.zero,0,hc.zero,(sub_zero _).symm⟩,?_,?_⟩
  · rintro _ _ ⟨x,hx',y,hy,rfl⟩ ⟨a,ha,b,hb,rfl⟩
    exact ⟨x+a,hx.add hx' ha,y+b,hc.add hy hb,by abel⟩
  rintro t _ ht ⟨x,hx',y,hy,rfl⟩
  exact ⟨t • x,hx.scale ht hx',t • y,hc.scale ht hy,smul_sub _ _ _⟩

theorem step_eq [FiniteDimensional ℝ E] (hx : Region X) (hc : Region C) :
    step X C = C ∩ closure (minusCone X C) := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    refine ⟨hz,?_⟩
    by_contra hn
    obtain ⟨f,hf,hf'⟩ := (minus_region hx hc).close.separate isClosed_closure hn
    have hm : -f ∈ allowed X C := by
      constructor
      · intro v hv
        have hu := hf (0-v) (subset_closure ⟨0,hx.zero,v,hv,rfl⟩)
        simpa only [zero_sub,map_neg,LinearMap.neg_apply] using hu
      intro v hv
      have hu := hf (v-0) (subset_closure ⟨v,hv,0,hc.zero,rfl⟩)
      rw [sub_zero] at hu
      exact neg_nonpos.mpr hu
    exact hf'.ne (neg_eq_zero.mp (he _ hm))
  rintro ⟨hz,hz'⟩
  refine ⟨hz,fun u hu => le_antisymm ?_ (hu.1 _ hz)⟩
  have hs : minusCone X C ⊆ {z | u z ≤ 0} := by
    rintro _ ⟨x,hx',v,hv,rfl⟩
    change u (x-v) ≤ 0
    rw [map_sub]
    exact sub_nonpos.mpr ((hu.2 _ hx').trans (hu.1 _ hv))
  exact closure_minimal hs
    (isClosed_le u.continuous_of_finiteDimensional continuous_const) hz'

theorem step_subset (X C : Set E) : step X C ⊆ C := fun _ hz => hz.1

theorem survives {z : E} (hx : z ∈ X) (hc : z ∈ C) : z ∈ step X C :=
  ⟨hc,fun _ hu => le_antisymm (hu.2 _ hx) (hu.1 _ hc)⟩

theorem exposing_step [FiniteDimensional ℝ E] (X C : Set E) :
    ∃ u ∈ allowed X C, step X C = cut C u := by
  obtain ⟨U,hu,hs⟩ := spanning_tests (allowed X C)
  let u := ∑ f ∈ U, f
  have he (z : E) : u z = ∑ f ∈ U, f z := LinearMap.sum_apply _ _ _
  have hm : u ∈ allowed X C := by
    refine ⟨fun z hz => ?_,fun z hz => ?_⟩
    · rw [he]
      exact Finset.sum_nonneg fun f hf => (hu hf).1 z hz
    rw [he]
    exact Finset.sum_nonpos fun f hf => (hu hf).2 z hz
  refine ⟨u,hm,Set.Subset.antisymm (fun _ hz => ⟨hz.1,hz.2 u hm⟩) ?_⟩
  rintro z ⟨hz,h0⟩
  have hz' : ∑ f ∈ U, f z = 0 := (he z).symm.trans h0
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun f hf => (hu hf).1 z hz).mp hz'
  exact ⟨hz,hs (LinearMap.applyₗ z) ht⟩

end TangentChains.Difference

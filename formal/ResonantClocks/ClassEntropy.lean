import ResonantClocks.ClassKernels

/-! Quotient maps of class labels, observed either in the class or in
the whole product, define exactly the same finite partitions. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {J : Type*} [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j))

theorem quotient_by_factor (V : Submodule ℝ (∀ j, Y j)) (j : J) {X : Type*}
    (f g : X → Y j) :
    V.mkQ ∘ (Pi.single j ∘ f) = V.mkQ ∘ (Pi.single j ∘ g) ↔
      (factor V j).mkQ ∘ f = (factor V j).mkQ ∘ g := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro x
  change V.mkQ (Pi.single j (f x)) = V.mkQ (Pi.single j (g x)) ↔
    (factor V j).mkQ (f x) = (factor V j).mkQ (g x)
  rw [← LinearMap.sub_mem_ker_iff,← LinearMap.sub_mem_ker_iff,V.ker_mkQ,(factor V j).ker_mkQ]
  change Pi.single j (f x) - Pi.single j (g x) ∈ V ↔ Pi.single j (f x - g x) ∈ V
  rw [Pi.single_sub]

variable [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (B : ∀ j n, W j n → X j n → Y j)
    (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    (h : ∀ j, Submodule ℝ (Y j) → ℝ)

def embedded (j : J) (n : ℕ) (w : W j n) : X j n → ∀ j, Y j :=
  Pi.single j ∘ B j n w

def sumPrice (V : Submodule ℝ (∀ j, Y j)) : ℝ := ∑ j, h j (factor V j)

def ClassRates : Prop :=
  ∀ j (U : Submodule ℝ (Y j)),
    (∀ g : Y j ≃ₗ[ℝ] Y j, g ∈ H j → U.map g.toLinearMap = U) →
    Tendsto (fun n => (μ j n).H (fun w => U.mkQ ∘ B j n w) / time j n) atTop (𝓝 (h j U))

theorem class_prices (hl : ClassRates H B μ time h) :
    HasPrices (operators H) (embedded B) μ time (sumPrice h) := by
  apply prices_of_class_limits _ _ _ _ (fun j V => h j (factor V j))
  intro j V hV
  have hh := hl j (factor V j) (factor_invariant H hV j)
  refine hh.congr ?_
  intro n
  refine congrArg (fun t => t / time j n) ((μ j n).H_congr ?_)
  intro w v
  exact (quotient_by_factor V j (B j n w) (B j n v)).symm

variable [∀ j, FiniteDimensional ℝ (Y j)]

theorem countable_class_prices (hl : ClassRates H B μ time h) :
    ∃ S : Set (∀ j, Submodule ℝ (Y j)), S.Countable ∧ (∀ U ∈ S, invariant H U) ∧
      ∀ V, invariant H V → ∃ U ∈ S, (∀ j, U j ≤ V j) ∧
        (∑ j, h j (U j)) = ∑ j, h j (V j) := by
  obtain ⟨S,hs,hS,hr⟩ := countable_prices (operators H) (embedded B) μ time
    (class_prices H B μ time h hl)
  refine ⟨factor '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨V,hV,rfl⟩
    exact factor_invariant H (hS V hV)
  · intro V hV
    obtain ⟨U,hU,hu,he⟩ := hr _ (pi_stable H hV)
    refine ⟨factor U,Set.mem_image_of_mem _ hU,?_,?_⟩
    · intro j
      have hm := Submodule.comap_mono (f := LinearMap.single ℝ Y j) hu
      change factor U j ≤ factor (Submodule.pi Set.univ V) j at hm
      rwa [factor_pi] at hm
    · simpa only [sumPrice,factor_pi] using he

end ResonantClocks.LabelTests

import TangentChains.ActiveCore
import TangentChains.Perturbation

/-! The deficit relative to a countable limit chain is a finite
maximum. Finite-dimensional spanning tests promote null differences
at each contact to membership in the dual face, eventually and
simultaneously at every contact. -/

noncomputable section
namespace TangentChains

open ChainOptima ChainOptima.Positive MeasureTheory SharpChain Filter Topology
open scoped Classical

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α) {A : Set α} {T : ℕ → Finset α}

def slack (A : Set α) (p : E) : ℝ := C.mass Aᶜ p - C.value p

def variation (A : Set α) (U : Finset α) : E →ₗ[ℝ] ℝ :=
  C.mass (A \ U) - C.mass ((U : Set α) \ A)

theorem slack_maximum {g : ι → E →ₗ[ℝ] ℝ} (hg : C.formula g) (A : Set α) :
    MaximumOn C.cone (fun i => C.mass Aᶜ - g i) (slack C A) := by
  intro p hp
  obtain ⟨i,hi⟩ := hg.2 p hp
  exact ⟨fun j => sub_le_sub_left (hg.1 j p hp) _,i,by rw [LinearMap.sub_apply,slack,hi]⟩

variable [MeasurableSingletonClass α]

theorem slack_upper (hl : IndicatorLimit T A) (ht : ∀ j, LinearSet (T j)) :
    C.upper (C.mass Aᶜ) := by
  intro p hp
  rw [C.eval hp]
  exact distance_le_countable _ hl.countable (hl.linear ht)

theorem slack_shift {p : E} (hp : p ∈ C.cone) (ha : A.Countable) (U : Finset α) :
    slack C A p + variation C A U p = C.cost U p - C.value p := by
  rw [slack,variation,LinearMap.sub_apply,C.eval hp,C.eval hp,C.eval hp,C.cost_eq hp,
    outside_difference (C.law p) ha U.finite_toSet.countable]
  ring

theorem variation_limit (hl : IndicatorLimit T A) (p : E) (hp : p ∈ C.cone) :
    Tendsto (fun j => variation C A (T j) p) atTop (𝓝 0) := by
  simp only [variation,LinearMap.sub_apply,C.eval hp]
  exact hl.error_tendsto _

variable [FiniteDimensional ℝ E]

theorem variation_in_face (hl : IndicatorLimit T A) (ht : ∀ j, LinearSet (T j)) :
    ∀ᶠ j in atTop, variation C A (T j) ∈ Submodule.span ℝ (DualFace C.cone (slack C A)) := by
  let Z := {p | p ∈ C.cone ∧ slack C A p = 0}
  obtain ⟨U,hu,hs⟩ := spanning_tests Z
  have he : ∀ᶠ j in atTop, ∀ p ∈ U,
      C.mass (A \ T j) p = 0 ∧ C.mass ((T j : Set α) \ A) p = 0 := by
    refine (eventually_all_finset U).mpr ?_
    intro p hp
    obtain ⟨hp',hz⟩ := hu hp
    have ha := sub_eq_zero.mp hz
    rw [C.eval hp'] at ha
    simp only [C.eval hp']
    exact hl.eventual_null ht (C.gap hp') ha
  filter_upwards [he] with j hj
  have hface (B : Set α) (hb : ∀ p ∈ U, C.mass B p = 0) :
      C.mass B ∈ Submodule.span ℝ (DualFace C.cone (slack C A)) := by
    refine Submodule.subset_span (show C.mass B ∈ DualFace C.cone (slack C A) from ?_)
    intro p hp
    exact ⟨by rw [C.eval hp]; exact measureReal_nonneg,fun hz => hs _ hb _ ⟨hp,hz⟩⟩
  exact Submodule.sub_mem _ (hface _ (fun p hp => (hj p hp).1))
    (hface _ (fun p hp => (hj p hp).2))

end TangentChains

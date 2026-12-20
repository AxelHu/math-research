import TangentChains.Indicator
import TangentChains.Pivot

/-! Positive optimal cores have no finite accumulation point. In
particular a sequence of distinct cores contains a subsequence with
an infinite indicator limit. -/

noncomputable section
namespace TangentChains

open ChainOptima Filter
open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {D : Set (α → ℝ)}
    {S : Finset ι} {W : ι → α → ℝ} {A : Set α} {T : ℕ → Finset α}

theorem finite_cores_iff (hp : Hereditary P) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    (Cores P D).Finite ↔ ∃ F, Covers P D F := by
  constructor
  · intro hf
    have hg := hf.biUnion (t := fun T => (T : Set α)) fun T _ => T.finite_toSet
    refine ⟨hg.toFinset,?_⟩
    intro w hw U hu x hx
    have hc : positiveCore w U ∈ Cores P D :=
      ⟨w,hw,hu.core hp (hn w hw),fun _ hy => (Finset.mem_filter.mp hy).2⟩
    exact hg.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨_,hc,hx⟩)
  rintro ⟨F,hf⟩
  refine F.powerset.finite_toSet.subset ?_
  rintro U ⟨w,hw,hu,hpos⟩
  exact Finset.mem_powerset.mpr fun x hx =>
    hf w hw U hu (Finset.mem_filter.mpr ⟨hx,hpos x hx⟩)

theorem finite_limit_stationary (hp : Hereditary P) (hr : Represented D S W)
    (hw : ∀ i, Controlled P (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x)
    (ht : ∀ j, T j ∈ Cores P D) (hl : IndicatorLimit T A) (ha : A.Finite) :
    ∀ᶠ j in atTop, T j = ha.toFinset := by
  obtain ⟨H,hH⟩ := pivot hp hr hw hn ha.toFinset
  have hu : (ha.toFinset : Set α) ⊆ A := fun _ hx => ha.mem_toFinset.mp hx
  filter_upwards [hl.contains hu,hl.on_finset H] with j hj hh
  apply hH _ (ht j) hj
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
  exact hx'' (ha.mem_toFinset.mpr ((hh x h).mp hx'))

theorem infinite_core_limit (hp : Hereditary P) (hr : Represented D S W)
    (hw : ∀ i, Controlled P (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x)
    (ht : ∀ j, T j ∈ Cores P D) (hi : Function.Injective T) :
    ∃ (φ : ℕ → ℕ) (A : Set α), StrictMono φ ∧ IndicatorLimit (T ∘ φ) A ∧ A.Infinite := by
  obtain ⟨φ,A,hφ,hl⟩ := indicator_subsequence T
  refine ⟨φ,A,hφ,hl,?_⟩
  intro ha
  have h := finite_limit_stationary hp hr hw hn (fun j => ht (φ j)) hl ha
  obtain ⟨n,h⟩ := eventually_atTop.1 h
  have he := hi (Eq.trans (h n le_rfl) (h (n+1) n.le_succ).symm)
  exact (hφ n.lt_succ_self).ne he

theorem summable_core_limit [Module.Finite ℝ (Submodule.span ℝ D)] (hp : Hereditary P)
    (hs : ∀ w ∈ D, Summable w) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x)
    (ht : ∀ j, T j ∈ Cores P D) (hi : Function.Injective T) :
    ∃ (φ : ℕ → ℕ) (A : Set α), StrictMono φ ∧ IndicatorLimit (T ∘ φ) A ∧ A.Infinite := by
  obtain ⟨_,_,hr,hw⟩ := finite_generators D (B := Controlled P)
    Controlled.zero (fun w hw => controlled_summable P (hs w hw))
  exact infinite_core_limit hp hr hw hn ht hi

end TangentChains

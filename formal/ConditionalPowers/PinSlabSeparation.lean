import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Uniform separation of a full source in every scalar direction. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open Set Filter Topology Metric

theorem uniform_threshold {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsCompact K) (P : T → ℝ → Prop)
    (hmono : ∀ x a b, a ≤ b → P x b → P x a)
    (hp : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, P y r) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, P x r := by
  apply hK.induction_on (p := fun S => ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, P x r)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T h ⟨r,hr,hT⟩
    exact ⟨r,hr,fun x hx => hT x (h hx)⟩
  · rintro S T ⟨r,hr,hS⟩ ⟨s,hs,hT⟩
    refine ⟨min r s, lt_min hr hs, ?_⟩
    rintro x (h | h)
    · exact hmono x _ _ (min_le_left ..) (hS x h)
    · exact hmono x _ _ (min_le_right ..) (hT x h)
  · intro x hx
    obtain ⟨r,hr,h⟩ := hp x hx
    exact ⟨{y | P y r}, mem_nhdsWithin_of_mem_nhds h, r, hr, fun _ hy => hy⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The full-span condition only tests whether each unit row distinguishes
two points of the coded set. No estimate on slab masses is assumed. -/
theorem separation {Ω : Type*} (π : Ω → X)
    (full : ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ∃ x y, L (π x) ≠ L (π y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ∀ c : ℝ, ∃ x, 3*δ < |L (π x)-c| := by
  obtain ⟨d,hd,h⟩ := uniform_threshold (isCompact_sphere (0 : X →L[ℝ] ℝ) 1)
    (fun L r => ∃ x y, r < |L (π x) - L (π y)|)
    (fun _ _ _ h ⟨x,y,hxy⟩ => ⟨x,y,h.trans_lt hxy⟩) (by
      intro L hL
      obtain ⟨x,y,hxy⟩ := full L (by simpa using hL)
      let f := fun R : X →L[ℝ] ℝ => |R (π x) - R (π y)|
      have hf : Continuous f := by unfold f; fun_prop
      have hp : 0 < f L := abs_pos.mpr (sub_ne_zero.mpr hxy)
      refine ⟨f L/2, half_pos hp, ?_⟩
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))] with R hR
      exact ⟨x,y,hR⟩)
  refine ⟨d/6,by positivity,?_⟩
  intro L hL c
  obtain ⟨x,y,hxy⟩ := h L (by simpa using hL)
  by_contra! h'
  have h₀ := abs_sub_le (L (π x)) c (L (π y))
  rw [abs_sub_comm c] at h₀
  linarith [h' x,h' y]

/-- Uniform lower bound on the pulled-back row for a finite family
of invertible components. Components of zero mass can be ignored. -/
theorem expansion {I : Type*} [Fintype I] (p : I → ℝ) (A : I → X →L[ℝ] X)
    (hs : ∀ i, 0 < p i → Function.Surjective (A i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i, 0 < p i →
      ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ρ ≤ ‖L.comp (A i)‖ := by
  let J := {i // 0 < p i}
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  letI : Finite J := Subtype.finite
  have hK := (isCompact_univ (X:=J)).prod (isCompact_sphere (0 : X →L[ℝ] ℝ) 1)
  let f := fun z : J × (X →L[ℝ] ℝ) => ‖z.2.comp (A z.1)‖
  have hA : Continuous (fun i : J => A i) := continuous_of_discreteTopology
  have hf : Continuous f := (continuous_snd.clm_comp (hA.comp continuous_fst)).norm
  obtain ⟨d,hd,h⟩ := uniform_threshold hK (fun z r => r ≤ f z)
    (fun _ _ _ hab h => hab.trans h) (by
      rintro ⟨i,L⟩ ⟨_,hL⟩
      have hl : ‖L‖ = 1 := by simpa using hL
      have hn : L.comp (A i) ≠ 0 := by
        intro e
        have hz : L = 0 := by
          ext x
          obtain ⟨y,rfl⟩ := hs i i.property x
          exact DFunLike.congr_fun e y
        simp [hz] at hl
      have hp : 0 < f (i,L) := norm_pos_iff.mpr hn
      exact ⟨_, half_pos hp, hf.continuousAt.eventually (le_mem_nhds (half_lt_self hp))⟩)
  refine ⟨min d (1/2),by positivity,(min_le_right ..).trans_lt (by norm_num),?_⟩
  intro i hi L hL
  exact (min_le_left ..).trans (h (⟨i,hi⟩,L) ⟨mem_univ _,by simpa using hL⟩)

end ConditionalPowers.PinSlab

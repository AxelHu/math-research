import DependentRotations.WeakMatrixPrecision

/-!
# An elementary rank constraint for a pencil of linear maps

An additional direction at first order would give a higher rank by
openness of linear independence, without differentiating the rank.
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open Module Topology Filter

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]

theorem kernel_image (f g : W →ₗ[ℝ] V)
    (h : ∀ t : ℝ, finrank ℝ (f + t • g).range ≤ finrank ℝ f.range)
    (x : W) (hx : f x = 0) : g x ∈ f.range := by
  classical
  by_contra hn
  let n := finrank ℝ f.range
  let b := finBasis ℝ f.range
  choose y hy using fun i : Fin n => (b i).property
  let u (t : ℝ) : Option (Fin n) → V
    | none => g x
    | some i => (f + t • g) (y i)
  have he : u 0 ∘ some = f.range.subtype ∘ b := by
    funext i
    simp [u,hy]
  have hi : LinearIndependent ℝ (u 0) := by
    rw [linearIndependent_option,he]
    refine ⟨b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr f.range.subtype_injective),?_⟩
    apply fun ha => hn (Submodule.span_le.mpr ?_ ha)
    rintro _ ⟨i,rfl⟩
    exact (b i).property
  have hc : Continuous u := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_const
    · simp only [u,LinearMap.add_apply,LinearMap.smul_apply]
      fun_prop
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto 0).eventually hi.eventually)
  let t := ε/2
  have ht : 0 < t := by unfold t; positivity
  have hit := hu (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; unfold t; linarith)
  have hl : Submodule.span ℝ (Set.range (u t)) ≤ (f + t • g).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_|i,rfl⟩
    · refine ⟨t⁻¹ • x,?_⟩
      simp [u,hx,inv_smul_smul₀ ht.ne']
    · exact ⟨y i,rfl⟩
  have hb := (Submodule.finrank_mono hl).trans (h t)
  rw [finrank_span_eq_card hit,Fintype.card_option,Fintype.card_fin] at hb
  exact Nat.not_succ_le_self n hb

end DependentRotations.Mixing.Single

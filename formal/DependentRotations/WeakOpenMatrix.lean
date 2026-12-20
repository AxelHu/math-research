import DependentRotations.WeakRevisit

/-!
# Openness of the identity component of a compact matrix group

It is enough for the representation kernel to lie in the identity
component. We use neither a closed subgroup theorem nor Lie theory.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem power_hits {x y : K} (hx : 0 < ‖displacement ρ x‖) (hy : 0 < ‖displacement ρ y‖)
    (hu : ‖displacement ρ x‖ < 1/4) (hs : ‖displacement ρ y‖ < ‖displacement ρ x‖/4)
    (hd : ‖unitDirection (displacement ρ x) - unitDirection (displacement ρ y)‖ < 1/4) :
    ∃ k : ℕ, rotationDist ρ x (y^k) < rotationDist ρ x 1 := by
  obtain ⟨k,hk,he⟩ := direction_round hx hy hs hd
  refine ⟨k,?_⟩
  rw [← displacement_sub, ← displacement_norm]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ ((k:ℝ) • displacement ρ y) _)
  rw [norm_sub_rev ((k:ℝ) • displacement ρ y)]
  have ht := (displacement_power_error ρ y k).trans
    (pow_le_pow_left₀ (by positivity) hk 2)
  nlinarith

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [FiniteDimensional ℝ E]

theorem open_component_of_kernel (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hk : ρ.ker ≤ Subgroup.connectedComponentOfOne K) :
    IsOpen (connectedComponent (1 : K)) := by
  by_contra ho
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hz (g : K) (hg : rotationDist ρ g 1 = 0) : g ∈ connectedComponent (1 : K) := by
    have he : rotationOp ρ g = 1 := by
      rw [rotationDist,rotationOp_one,norm_eq_zero,sub_eq_zero] at hg
      exact hg
    apply hk
    apply MonoidHom.mem_ker.mpr
    exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun he x
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hp hs hg using fun i => small_separated_of_not_open
    (rotation_bracket_distance ρ) (ht.sub continuous_const).norm hz ho (hr i)
  have hp' (i : ℕ) : 0 < ‖displacement ρ (x i)‖ := by
    rw [displacement_norm]
    exact hp i
  have hu : Tendsto (fun i => ‖displacement ρ (x i)‖) atTop (𝓝 0) := by
    simp only [displacement_norm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr'
      (fun i => (hp i).le) (fun i => (hs i).le)
  obtain ⟨i,j,hi,hj,hd⟩ := direction_revisit _ hp' hu
  obtain ⟨k,hk'⟩ := power_hits ρ (hp' i) (hp' j) hi hj hd
  have hji : ‖displacement ρ (x j)‖ < ‖displacement ρ (x i)‖ := by linarith [hp' i]
  rw [displacement_norm,displacement_norm] at hji
  exact hk'.not_ge (hg i (x j) hji k)

theorem open_component_of_rotation (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) : IsOpen (connectedComponent (1 : K)) := by
  apply open_component_of_kernel ρ hc
  intro g hg
  have he := hf ((MonoidHom.mem_ker.mp hg).trans (map_one ρ).symm)
  exact he.symm ▸ (Subgroup.connectedComponentOfOne K).one_mem

end DependentRotations.Mixing

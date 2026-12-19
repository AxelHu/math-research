import MultiplicativeConvolutions.DifferentialTransversality

/-! Uniform norm control of the transposed differential on compact sets
of full row rank. The directional lower bound is used before
normalizing an exceptional Fourier box center. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactDifferentialBounds
open Set Metric Finset Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.UniformAnalyticJet
open MultiplicativeConvolutions.ActualDifferentialRows
open scoped Matrix

variable {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem continuousOn_matrix_vecMul {K : Set X} (A : X→Matrix J I ℝ)
    (hA : ∀ i j, ContinuousOn (fun x=>A x i j) K) :
    ContinuousOn (fun p : X×(J→ℝ)=>p.2 ᵥ* A p.1) (K ×ˢ Set.univ) := by
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun p : X×(J→ℝ)=>∑ j,p.2 j * A p.1 j i) _
  exact continuousOn_finset_sum _ (fun j _=>
    ((continuous_apply j).comp continuous_snd).continuousOn.mul
      ((hA j i).comp continuousOn_fst (fun p hp=>hp.1)))

theorem compact_vecMul_bounds {K : Set X} (hK : IsCompact K) (A : X→Matrix J I ℝ)
    (hA : ∀ i j, ContinuousOn (fun x=>A x i j) K)
    (hRank : ∀ x∈K,∀ ξ : J→ℝ,ξ ᵥ* A x=0 → ξ=0) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ x∈K,∀ ξ : J→ℝ,
      c*‖ξ‖≤‖ξ ᵥ* A x‖ ∧ ‖ξ ᵥ* A x‖≤C*‖ξ‖ := by
  let V := Metric.sphere (0 : J→ℝ) 1
  have hV : IsCompact V := isCompact_sphere _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let f (p : K×V) : ℝ := ‖p.2.1 ᵥ* A p.1.1‖
  have hfc : Continuous f := by
    have H := ((continuousOn_matrix_vecMul A hA).norm).comp_continuous
      (f:=fun p : K×V=>(p.1.1,p.2.1))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p=>⟨p.1.2,Set.mem_univ _⟩)
    exact H
  have hPos (p : K×V) : 0<f p := by
    apply norm_pos_iff.mpr
    intro hp
    have hξ := hRank p.1.1 p.1.2 p.2.1 hp
    have hOne := p.2.2
    simp [hξ,V] at hOne
  obtain ⟨_,c,hc,hcF⟩ := compact_uniform_nonzero_order (fun _ : ℕ=>f) (fun _=>hfc) (fun p=>⟨0,hPos p⟩)
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image hfc.continuousOn
  let C := max L 1
  refine ⟨c,C,hc,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx ξ
  by_cases hz : ξ=0
  · simp [hz,zero_vecMul]
  have hξ : 0<‖ξ‖ := norm_pos_iff.mpr hz
  let u := ‖ξ‖⁻¹ • ξ
  have hu' : ‖u‖=1 := by dsimp [u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ),inv_mul_cancel₀ hξ.ne']
  have hu : u∈V := by simpa only [V,mem_sphere,dist_zero_right] using hu'
  have h1 : c≤‖u ᵥ* A x‖ := by
    obtain ⟨_,_,H⟩ := hcF (⟨x,hx⟩,⟨u,hu⟩)
    exact H
  have h2 : ‖u ᵥ* A x‖≤C :=
    (hL ⟨(⟨x,hx⟩,⟨u,hu⟩),Set.mem_univ _,rfl⟩).trans (le_max_left _ _)
  have hCalc : ‖u ᵥ* A x‖=‖ξ ᵥ* A x‖/‖ξ‖ := by
    dsimp [u]
    rw [Matrix.smul_vecMul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ),←div_eq_inv_mul]
  rw [hCalc] at h1 h2
  exact ⟨(le_div_iff₀ hξ).mp h1,(div_le_iff₀ hξ).mp h2⟩

end MultiplicativeConvolutions.CompactDifferentialBounds

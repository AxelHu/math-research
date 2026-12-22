import CutOverlaps.PairOpenChart

/-! Pull back regular analytic curves through the chart. The
inverse parameter remains continuous on an ambient neighborhood,
including at noncompact ends of the curve. -/

noncomputable section
open Set Function
namespace RealMultipliers.Chart

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} (C : Chart Ω U h k)
    {Γ : Set ℂ}

include C

theorem pull_regular (inside : Γ ⊆ U) (reg : RegularCurve Γ) :
    RegularCurve (Ω ∩ h ⁻¹' Γ) := by
  rintro z ⟨hz,hit⟩
  obtain ⟨V,l,r,γ,ρ,op,hv,lt,an,nz,eq,cont,left⟩ := reg (h z) hit
  have img {s : ℝ} (hs : s ∈ Ioo l r) : γ s ∈ Γ ∩ V := eq ▸ mem_image_of_mem γ hs
  have maps : MapsTo γ (Ioo l r) U := fun _ hs => inside (img hs).1
  refine ⟨Ω ∩ h ⁻¹' V,l,r,k ∘ γ,ρ ∘ h,C.hol.continuousOn.isOpen_inter_preimage C.source op,
    ⟨hz,hv⟩,lt,?_,?_,?_,?_,?_⟩
  · exact fun s hs => (analytic_real (C.inv _ (maps hs))).comp (an s hs)
  · intro s hs
    have der := ((C.inv _ (maps hs)).differentiableAt.hasDerivAt.comp s
      (an _ hs).differentiableAt.hasDerivAt).deriv
    rw [der]
    exact mul_ne_zero (C.flip.nonzero (maps hs)) (nz _ hs)
  · apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have mem := C.backward (maps hs)
      have back := C.right (maps hs)
      exact ⟨⟨mem,show h (k (γ s)) ∈ Γ by rw [back]; exact (img hs).1⟩,
        mem,show h (k (γ s)) ∈ V by rw [back]; exact (img hs).2⟩
    rintro y ⟨⟨hy,hΓ⟩,_,hyV⟩
    have mem : h y ∈ γ '' Ioo l r := by rw [eq]; exact ⟨hΓ,hyV⟩
    obtain ⟨s,hs,same⟩ := mem
    exact ⟨s,hs,(congrArg k same).trans (C.left hy)⟩
  · exact cont.comp (C.hol.continuousOn.mono inter_subset_left) (fun _ hy => hy.2)
  intro s hs
  exact (congrArg ρ (C.right (maps hs))).trans (left hs)

theorem pull_closed (op : IsOpen (U \ Γ)) : IsOpen (Ω \ (Ω ∩ h ⁻¹' Γ)) := by
  have eq : Ω \ (Ω ∩ h ⁻¹' Γ) = Ω ∩ h ⁻¹' (U \ Γ) := by
    ext z
    exact ⟨fun hz => ⟨hz.1,C.forward hz.1,fun hp => hz.2 ⟨hz.1,hp⟩⟩,
      fun hz => ⟨hz.1,fun hp => hz.2.2 hp.2⟩⟩
  rw [eq]
  exact C.hol.continuousOn.isOpen_inter_preimage C.source op

theorem pull_nonempty (live : Γ.Nonempty) (inside : Γ ⊆ U) :
    (Ω ∩ h ⁻¹' Γ).Nonempty := by
  obtain ⟨y,hy⟩ := live
  exact ⟨k y,C.backward (inside hy),show h (k y) ∈ Γ by rwa [C.right (inside hy)]⟩

theorem pull_image (inside : Γ ⊆ U) (u : ℂ → ℂ) :
    (u ∘ h) '' (Ω ∩ h ⁻¹' Γ) = u '' Γ := by
  apply Subset.antisymm
  · rintro _ ⟨z,⟨_,hz⟩,rfl⟩
    exact ⟨h z,hz,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨k y,⟨C.backward (inside hy),show h (k y) ∈ Γ by rwa [C.right (inside hy)]⟩,
    congrArg u (C.right (inside hy))⟩

end RealMultipliers.Chart

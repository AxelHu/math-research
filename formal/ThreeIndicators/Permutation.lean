import ThreeIndicators.Optimum

/-! The optimum is invariant under relabeling. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {T U V : Set Ω}
variable {μ : Measure Ω} {x y z : ℝ}

theorem ratio_rotate (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) :
    ratio μ x y z T U V = ratio μ y z x U V T := by
  have h : assignments μ x y z T U V = assignments μ y z x U V T :=
    Set.Subset.antisymm (fun _ ha => rotate_mem (rotate_mem ha)) (fun _ ha => rotate_mem ha)
  rw [ratio,ratio,h]
  simp only [rootIntegral,add_assoc,add_comm]

theorem flip_mem {a : ℝ} (h : a ∈ assignments μ x y z T U V) :
    a ∈ assignments μ x z y T V U := by
  obtain ⟨E,F,G,he,rfl⟩ := h
  exact ⟨_,_,_,he.flip,cost_flip μ x y z E F G⟩

theorem ratio_flip (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) :
    ratio μ x y z T U V = ratio μ x z y T V U := by
  have h : assignments μ x y z T U V = assignments μ x z y T V U :=
    Set.Subset.antisymm (fun _ ha => flip_mem ha) (fun _ ha => flip_mem ha)
  rw [ratio,ratio,h]
  simp only [rootIntegral,add_assoc,add_comm,add_left_comm]

theorem attainable_rotate {a : ℝ} (h : a ∈ attainable x y z) : a ∈ attainable y z x := by
  obtain ⟨Ω,mΩ,μ,T,U,V,hμ,hT,hU,hV,hd,rfl⟩ := h
  have he : assignments μ x y z T U V = assignments μ y z x U V T :=
    Set.Subset.antisymm (fun _ ha => rotate_mem (rotate_mem ha)) (fun _ ha => rotate_mem ha)
  rw [he] at hd
  exact ⟨Ω,mΩ,μ,U,V,T,hμ,hU,hV,hT,hd,ratio_rotate μ x y z T U V⟩

theorem attainable_flip {a : ℝ} (h : a ∈ attainable x y z) : a ∈ attainable x z y := by
  obtain ⟨Ω,mΩ,μ,T,U,V,hμ,hT,hU,hV,hd,rfl⟩ := h
  have he : assignments μ x y z T U V = assignments μ x z y T V U :=
    Set.Subset.antisymm (fun _ ha => flip_mem ha) (fun _ ha => flip_mem ha)
  rw [he] at hd
  exact ⟨Ω,mΩ,μ,T,V,U,hμ,hT,hV,hU,hd,ratio_flip μ x y z T U V⟩

theorem K_rotate (x y z : ℝ) : K x y z = K y z x :=
  congrArg sSup (Set.Subset.antisymm (fun _ ha => attainable_rotate ha)
    (fun _ ha => attainable_rotate (attainable_rotate ha)))

theorem K_flip (x y z : ℝ) : K x y z = K x z y :=
  congrArg sSup (Set.Subset.antisymm (fun _ ha => attainable_flip ha) (fun _ ha => attainable_flip ha))

theorem K_arbitrary_strict (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hne : ¬ (x = y ∧ y = z)) : K x y z < gain/3 := by
  rcases le_total y x with h₁|h₁
  · rcases le_total z y with h₂|h₂
    · exact K_strict_gain hz h₂ h₁ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)
    rcases le_total z x with h₃|h₃
    · rw [K_flip]
      exact K_strict_gain hy h₂ h₃ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)
    rw [← K_rotate z x y]
    exact K_strict_gain hy h₁ h₃ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)
  · rcases le_total z x with h₂|h₂
    · rw [K_rotate,K_flip]
      exact K_strict_gain hz h₂ h₁ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)
    rcases le_total z y with h₃|h₃
    · rw [K_rotate]
      exact K_strict_gain hx h₂ h₃ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)
    rw [← K_rotate z x y,K_flip]
    exact K_strict_gain hx h₁ h₃ (by by_contra! hh; exact hne ⟨by linarith,by linarith⟩)

theorem K_arbitrary (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    K x y z ≤ gain/3 ∧ (K x y z = gain/3 ↔ x = y ∧ y = z) := by
  by_cases he : x = y ∧ y = z
  · obtain ⟨rfl,rfl⟩ := he
    simp [K_equal hx]
  · have h := K_arbitrary_strict hx hy hz he
    exact ⟨h.le,iff_of_false h.ne he⟩

end ThreeIndicators

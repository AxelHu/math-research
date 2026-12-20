import DependentRotations.WeakAcceleration

/-!
# Short equal-count nets on the closed derived subgroup

Openness of the identity component is sufficient. It may be supplied by
local connectedness or by a separate matrix-group argument.
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [DecidableEq α] {v : α → K} {d : K → K → ℝ} {q : ℕ} {A η : ℝ}

theorem closedDerived_abelian_of_open (ho : IsOpen (connectedComponent (1 : K))) :
    letI : (closedDerived K).Normal := closedDerived_normal
    ∃ J : Subgroup (K ⧸ closedDerived K), J.FiniteIndex ∧ IsMulCommutative J := by
  let D := Subgroup.connectedComponentOfOne K
  haveI : Finite (K ⧸ D) := D.quotient_finite_of_isOpen ho
  haveI : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (closedDerived K).Normal := closedDerived_normal
  exact ⟨_,finite_quotient_image D _,abelian_quotient_image D _
    (componentDerived K).le_topologicalClosure⟩

theorem derived_short_nets (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hd : BracketDistance d) (h₁ : ∀ y, Continuous fun x => d x y)
    (h₂ : ∀ x, Continuous fun y => d x y)
    (hc : LocalBrackets (closedDerived K) d q A η) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (closedDerived K).subtype
      (fun g h : closedDerived K => d g h) v b := by
  apply hc.equalCount hd hA hη
  intro ε hε
  exact compact_initial_net (componentDerived K).isClosed_topologicalClosure.isCompact
    (products_dense (A := Subgroup.connectedComponentOfOne K) ho
      (componentDerived K).le_topologicalClosure le_rfl hv) h₁ h₂ hd.diag hε

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem rotation_short_nets_of_open (ho : IsOpen (connectedComponent (1 : K)))
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hc : LocalBrackets (closedDerived K) (rotationDist ρ) q A η) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (closedDerived K).subtype
      (fun g h : closedDerived K => rotationDist ρ g h) v b := by
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hr
  exact derived_short_nets ho hv (rotation_bracket_distance ρ)
    (fun _ => (ht.sub continuous_const).norm) (fun _ => (continuous_const.sub ht).norm)
    hc hA hη

theorem rotation_short_nets [LocallyConnectedSpace K]
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hc : LocalBrackets (closedDerived K) (rotationDist ρ) q A η) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∀ b ≥ r, EqualCountNets (closedDerived K).subtype
      (fun g h : closedDerived K => rotationDist ρ g h) v b :=
  hc.equalCount (rotation_bracket_distance ρ) hA hη
    (fun _ hε => rotation_initial_net ρ hv hr hε)

end DependentRotations.Mixing

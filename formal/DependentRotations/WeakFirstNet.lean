import DependentRotations.WeakInitial

/-!
# Fixed-block initial approximation on the closed derived subgroup
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K α : Type*} [Group K] [DecidableEq α]
  {H : Subgroup K} {v : α → K} {d : K → K → ℝ} {ε : ℝ} {b m : ℕ}

theorem InitialNet.explicit (h : InitialNet H v d b m ε) (g : H) :
    ∃ y : H, ∃ l : List ((Fin b → α) × (Fin b → α)), d y g ≤ ε ∧ l.length ≤ m ∧
      (∀ p ∈ l, counts (List.ofFn p.1) = counts (List.ofFn p.2)) ∧
      ratioProd (fun w => wordValue v (List.ofFn w)) l = H.subtype y := by
  obtain ⟨y,hy,l,hl,hv,he⟩ := h g
  exact ⟨y,l,hy.le,hl,fun p hp => (hv p hp).2.1,he⟩

theorem InitialNet.equal_labels [H.Normal] (h : InitialNet H v d b m ε) (g : H) :
    ∃ y : H, ∃ l : List (LetterPair α b), d y g < ε ∧ l.length ≤ m ∧
      (∀ p ∈ l, counts (List.ofFn p.1) = counts (List.ofFn p.2) ∧
        QuotientGroup.mk' H (wordValue v (List.ofFn p.1)) =
          QuotientGroup.mk' H (wordValue v (List.ofFn p.2))) ∧
      ratioProd (fun w => wordValue v (List.ofFn w)) l = H.subtype y := by
  obtain ⟨y,hy,l,hl,hv,he⟩ := h g
  exact ⟨y,l,hy,hl,fun p hp => ⟨(hv p hp).2.1,QuotientGroup.eq.mpr (hv p hp).2.2⟩,he⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [LocallyConnectedSpace K]

theorem derived_initial_net (hd : Dense (Subgroup.closure (Set.range v) : Set K))
    (h₁ : ∀ y, Continuous fun x => d x y) (h₂ : ∀ x, Continuous fun y => d x y)
    (h₀ : ∀ x, d x x = 0) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ b ≥ n, InitialNet (closedDerived K) v d b m ε := by
  apply compact_initial_net (H := closedDerived K) _ _ h₁ h₂ h₀ hε
  · exact (componentDerived K).isClosed_topologicalClosure.isCompact
  · exact products_dense (A := Subgroup.connectedComponentOfOne K) isOpen_connectedComponent
      (componentDerived K).le_topologicalClosure le_rfl hd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem rotation_initial_net (hd : Dense (Subgroup.closure (Set.range v) : Set K))
    (hc : ∀ y, Continuous fun g : K => ρ g y) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ b ≥ n, InitialNet (closedDerived K) v (rotationDist ρ) b m ε := by
  have hr : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  exact derived_initial_net hd (fun y => (hr.sub continuous_const).norm)
    (fun x => (continuous_const.sub hr).norm)
    (fun x => by rw [rotationDist, sub_self, norm_zero]) hε

end DependentRotations.Mixing

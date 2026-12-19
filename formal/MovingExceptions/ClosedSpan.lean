import MovingExceptions.OpenRank

/-! Closedness of containment on a fixed rank stratum, even with
varying subspaces over a field not equipped with a topology. -/
namespace MovingExceptions

open Module Submodule Filter Topology

variable {ι W K E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

theorem closed_span {α : Type*} {l : Filter α} [l.NeBot]
    (T : ι → W →ₗ[ℝ] E) (D : W →ₗ[ℝ] E) (x : W) (y : α → W)
    (hy : Tendsto y l (𝓝 x))
    (hr : ∀ᶠ a in l, finrank K (span K (Set.range (fun i => T i (y a)))) ≤
      finrank K (span K (Set.range (fun i => T i x))))
    (hd : ∀ᶠ a in l, D (y a) ∈ span K (Set.range (fun i => T i (y a)))) :
    D x ∈ span K (Set.range (fun i => T i x)) := by
  classical
  by_contra hx
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent K (Set.range (fun i => T i x))
  haveI := hi.finite
  letI := Fintype.ofFinite b
  choose j hj using fun u : b => hb u.property
  let F : Option b → W →ₗ[ℝ] E := fun z => z.elim D (fun u => T (j u))
  have h0 : LinearIndependent K (fun z => F z x) := by
    apply linearIndependent_option.mpr
    have eq : (fun z => F z x) ∘ some = (fun u : b => u.val) := funext hj
    rw [eq]
    refine ⟨hi,?_⟩
    have hbr : Set.range (fun u : b => (u : E)) = b := by
      ext z
      exact ⟨by rintro ⟨v,rfl⟩; exact v.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩
    rw [hbr,he]
    exact hx
  have ht : Tendsto (fun a (_ : Option b) => y a) l (𝓝 (fun _ => x)) :=
    tendsto_pi_nhds.mpr fun _ => hy
  have hop := open_independent F (fun _ => x) (fun a _ => y a) ht h0
  obtain ⟨a,ha,ha',ha''⟩ := (hop.and (hr.and hd)).exists
  let V := span K (Set.range (fun i => T i (y a)))
  have hv (z : Option b) : F z (y a) ∈ V := by
    cases z with
    | none => exact ha''
    | some u => exact subset_span (Set.mem_range_self (j u))
  let v (z : Option b) : V := ⟨F z (y a),hv z⟩
  have hver : LinearIndependent K v := LinearIndependent.of_comp V.subtype ha
  have hcard : Fintype.card (Option b) ≤ finrank K V := hver.fintype_card_le_finrank
  rw [Fintype.card_option,basis_card b hi,he] at hcard
  exact (Nat.not_succ_le_self _) (hcard.trans ha')

end MovingExceptions

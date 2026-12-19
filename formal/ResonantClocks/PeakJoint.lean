import ResonantClocks.RegularPatch

/-! A joint observation costs no extra rank on a fixed subspace if
and only if the extra observation is constant on the restricted
infinitesimal fibres on one open patch. The same then holds at
every regular point, with no generic qualifier on the extra map. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

variable (P : X → Y →ₗ[ℝ] Z) (L : X → Y →ₗ[ℝ] T)

omit [FiniteDimensional ℝ T] in
theorem peak_mono_joint (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω) (V : Submodule ℝ Y) :
    peakRank Ω P V ≤ peakRank Ω (fun x => (P x).prod (L x)) V := by
  obtain ⟨R,hr,_,⟨x,hx⟩,he⟩ := regular_patch hΩ.isPreconnected P hp V
    (Set.Subset.refl Ω) ho hΩ.nonempty
  rw [← he x hx]
  exact (joint_rank (P x) (L x) V).1.trans
    (rank_le_peak (fun z => (P z).prod (L z)) V (hr hx))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ T] in
theorem peak_regular {V : Submodule ℝ Y}
    (he : peakRank Ω (fun x => (P x).prod (L x)) V = peakRank Ω P V)
    {x : X} (hx : x ∈ Ω) (hr : finrank ℝ (V.map (P x)) = peakRank Ω P V) :
    V ⊓ (P x).ker ≤ (L x).ker := by
  apply (joint_rank (P x) (L x) V).2.mp
  refine le_antisymm ?_ (joint_rank (P x) (L x) V).1
  rw [hr,← he]
  exact rank_le_peak (fun z => (P z).prod (L z)) V hx

theorem peak_of_patch (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    (hl : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω) (U : Submodule ℝ Y)
    {S : Set X} (hs : S ⊆ Ω) (hs' : IsOpen S) (hn : S.Nonempty)
    (ht : ∀ x ∈ S, U ⊓ (P x).ker ≤ (L x).ker) :
    peakRank Ω (fun x => (P x).prod (L x)) U = peakRank Ω P U := by
  let J := fun x => (P x).prod (L x)
  have hj (y) : AnalyticOnNhd ℝ (fun x => J x y) Ω := (hp y).prod (hl y)
  obtain ⟨R,hr,_,⟨x,hx⟩,he⟩ := regular_patch hΩ.isPreconnected J hj U hs hs' hn
  apply le_antisymm _ (peak_mono_joint P L ho hΩ hp U)
  rw [← he x hx]
  exact ((joint_rank (P x) (L x) U).2.mpr (ht x (hr hx))).le.trans
    (rank_le_peak P U (hs (hr hx)))

theorem peak_hereditary (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    (hl : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {U V : Submodule ℝ Y} (huv : U ≤ V)
    (he : peakRank Ω (fun x => (P x).prod (L x)) V = peakRank Ω P V) :
    peakRank Ω (fun x => (P x).prod (L x)) U = peakRank Ω P U := by
  obtain ⟨R,hr,hr',hn,hx⟩ := regular_patch hΩ.isPreconnected P hp V
    (Set.Subset.refl Ω) ho hΩ.nonempty
  apply peak_of_patch P L ho hΩ hp hl U hr hr' hn
  exact fun x h => (inf_le_inf huv le_rfl).trans (peak_regular P L he (hr h) (hx x h))

end ResonantClocks.LabelTests

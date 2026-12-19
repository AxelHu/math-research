import ResonantClocks.PeakJoint

/-! Analytic closure for attained rank-plus-cost formulas. The existence
of one open patch implies the equality of the global minima. Conversely,
the equality forces the fibre inclusion at every regular point.
All statements concern the specified costs, with the image dimension
identification left to a separate theorem. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

variable {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {d e : ℝ} {U : Submodule ℝ Y}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω) (P : X → Y →ₗ[ℝ] Z)
    (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)

include ho hΩ hp

theorem peak_submodular (H : Set (Y →ₗ[ℝ] Y)) :
    submodular H (fun V => (peakRank Ω P V : ℝ)) := by
  intro V W hv hw
  obtain ⟨R,hr,hR,hn,h1⟩ := regular_patch hΩ.isPreconnected P hp (V ⊓ W)
    (Set.Subset.refl Ω) ho hΩ.nonempty
  obtain ⟨S,hs,_,⟨x,hx⟩,h2⟩ := regular_patch hΩ.isPreconnected P hp (V ⊔ W) hr hR hn
  have hmem := hr (hs hx)
  dsimp only
  rw [← h1 x (hs hx),← h2 x hx]
  exact (rank_submodular H (P x) V W hv hw).trans
    (add_le_add (Nat.cast_le.mpr (rank_le_peak P V hmem))
      (Nat.cast_le.mpr (rank_le_peak P W hmem)))

theorem analytic_least (hs : submodular H h)
    (ha : attains H (genericValue Ω P h) d) :
    ∃! U, leastKernel H (genericValue Ω P h) d U :=
  least_exists ((peak_submodular ho hΩ P hp H).add hs) ha

variable (L : X → Y →ₗ[ℝ] T) (hl : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    (ha : attains H (genericValue Ω P h) d)
    (hb : attains H (genericValue Ω (fun x => (P x).prod (L x)) h) e)
    (hc : leastKernel H (genericValue Ω P h) d U)

include hl ha hb hc

theorem analytic_joint :
    e = d ↔ peakRank Ω (fun x => (P x).prod (L x)) U = peakRank Ω P U := by
  have le' (V) := Nat.cast_le (α := ℝ) |>.mpr (peak_mono_joint P L ho hΩ hp V)
  have ext' (V : Submodule ℝ Y) (huv : U ≤ V)
      (he : (peakRank Ω (fun x => (P x).prod (L x)) V : ℝ) = peakRank Ω P V) :
      (peakRank Ω (fun x => (P x).prod (L x)) U : ℝ) = peakRank Ω P U :=
    Nat.cast_inj.mpr (peak_hereditary P L ho hΩ hp hl huv (Nat.cast_inj.mp he))
  exact (unchanged (f := fun V => (peakRank Ω P V : ℝ))
    (g := fun V => (peakRank Ω (fun x => (P x).prod (L x)) V : ℝ))
    (h := h) ha hb hc le' ext').trans Nat.cast_inj

theorem analytic_closure :
    (e = d ↔ ∀ x ∈ Ω, finrank ℝ (U.map (P x)) = peakRank Ω P U →
      U ⊓ (P x).ker ≤ (L x).ker) ∧
    (e = d ↔ ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
      ∀ x ∈ S, U ⊓ (P x).ker ≤ (L x).ker) := by
  have lift (he : e = d) := analytic_joint ho hΩ P hp L hl ha hb hc |>.mp he
  have localize (he : ∀ x ∈ Ω, finrank ℝ (U.map (P x)) = peakRank Ω P U →
      U ⊓ (P x).ker ≤ (L x).ker) :
      ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧ ∀ x ∈ S, U ⊓ (P x).ker ≤ (L x).ker := by
    obtain ⟨R,hr,hR,hn,hx⟩ := regular_patch hΩ.isPreconnected P hp U
      (Set.Subset.refl Ω) ho hΩ.nonempty
    exact ⟨R,hr,hR,hn,fun x h => he x (hr h) (hx x h)⟩
  have globalize (he : ∃ S : Set X, S ⊆ Ω ∧ IsOpen S ∧ S.Nonempty ∧
      ∀ x ∈ S, U ⊓ (P x).ker ≤ (L x).ker) : e = d := by
    obtain ⟨S,hs,hS,hn,h⟩ := he
    exact (analytic_joint ho hΩ P hp L hl ha hb hc).mpr
      (peak_of_patch P L ho hΩ hp hl U hs hS hn h)
  have he (eq : e = d) (x) (hx : x ∈ Ω) := peak_regular P L (lift eq) hx
  exact ⟨⟨he,globalize ∘ localize⟩,⟨localize ∘ he,globalize⟩⟩

end ResonantClocks.LabelTests

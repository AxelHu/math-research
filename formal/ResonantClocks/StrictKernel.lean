import ResonantClocks.JointRank

/-! A single minimizing kernel tests all possible extra rows, including
the case of equal prices on proper invariant subspaces. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem joint_mono {T : Type*} [AddCommGroup T] [Module ℝ T]
    (P : Y →ₗ[ℝ] Z) (L : Y →ₗ[ℝ] T) {d e : ℝ}
    (ha : attains H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d)
    (hb : attains H (fun V => (finrank ℝ (V.map (P.prod L)) : ℝ) + h V) e) :
    d ≤ e := by
  obtain ⟨⟨W,hW,he⟩,_⟩ := hb
  exact (ha.2 W hW).trans ((add_le_add_left (Nat.cast_le.mpr (joint_rank P L W).1) _).trans_eq he)

theorem strict_iff (P : Y →ₗ[ℝ] Z) {d : ℝ} (e : (Y →ₗ[ℝ] ℝ) → ℝ)
    (ha : attains H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d)
    (hb : ∀ L, attains H (fun V => (finrank ℝ (V.map (P.prod L)) : ℝ) + h V) (e L))
    {U : Submodule ℝ Y} (hc : leastKernel H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d U) :
    (∀ L : Y →ₗ[ℝ] ℝ, ¬ P.ker ≤ L.ker → d < e L) ↔ P.ker ≤ U := by
  constructor
  · intro hs v hv
    by_contra h
    have hne : v ∉ U ⊓ P.ker := fun hmem => h hmem.1
    obtain ⟨L,hL,hl⟩ := Submodule.exists_le_ker_of_notMem hne
    have he := (joint_price P L ha (hb L) hc).mpr hl
    exact (hs L (fun hsub => hL (hsub hv))).ne he.symm
  · intro hu L hl
    apply lt_of_le_of_ne (joint_mono P L ha (hb L))
    intro he
    have hi := (joint_price P L ha (hb L) hc).mp he.symm
    exact hl ((le_inf hu le_rfl).trans hi)

theorem countable_least {S : Set (Submodule ℝ Y)}
    (hS : ∀ V ∈ S, Stable H V)
    (hr : ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ h U = h V)
    (hs : submodular H h)
    (P : Y →ₗ[ℝ] Z) {d : ℝ}
    (ha : attains H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d) :
    ∃ U ∈ S, leastKernel H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) d U := by
  obtain ⟨U,hu,_⟩ := least_exists ((rank_submodular H P).add hs) ha
  refine ⟨U,least_in_list hS hr ?_ ha hu,hu⟩
  intro V W hvw
  exact Nat.cast_le.mpr (Submodule.finrank_mono (Submodule.map_mono (f := P) hvw))

end ResonantClocks.LabelTests

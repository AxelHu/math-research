import ContactProfiles.Tests

/-! Recovering actual lifts by adding an old zero. The upstream convex
geometry enters as a fiber minimum and an interior saturation condition. -/

noncomputable section
open Set

namespace ContactProfiles.QuotientData

variable {X E Y : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Section X E} (Q : QuotientData S Y)

/-- The cone Y sits in an additive ambient space Z. The objective G is
subadditive there, as for a maximum of finitely many linear forms. The
quotient evaluations on X distinguish points. -/
structure Ambient (Z : Type*) [AddCommGroup Z] where
  incl : Y → Z
  add_mem : ∀ u v, ∃ w, incl w = incl u + incl v
  H : Z →+ ℝ
  L : Z →+ (E → ℝ)
  G : Z → ℝ
  H_incl : ∀ y, H (incl y) = Q.h y
  L_incl : ∀ y p, L (incl y) p = Q.eval y p
  G_incl : ∀ y, G (incl y) = Q.R y
  subadd : ∀ z w, G (z + w) ≤ G z + G w
  separates : Function.Injective S.A

namespace Ambient

variable {Q} {Z : Type*} [AddCommGroup Z] (M : Q.Ambient Z)

def over (z : Z) (x : X) : Prop := M.H z = 1 ∧ ∀ p, M.L z p = S.A x p

/-- The interior lift may be outside the cone. Saturation supplies a
difference of old zeros, with no requirement on the minimizing value. -/
def saturated (I : Set X) : Prop :=
  ∀ x ∈ I, ∀ z, M.over z x → ∃ y u v : Y, Q.R u = 0 ∧ Q.R v = 0 ∧
    z + M.incl v = M.incl y + M.incl u

def minima (I : Set X) : Prop :=
  ∀ x ∈ I, ∃ z, M.over z x ∧ M.G z = S.F x

theorem actual_of_shift {x : X} {z : Z} (hz : M.over z x) (hm : M.G z = S.F x)
    {v y : Y} (hv : Q.R v = 0) (hy : z + M.incl v = M.incl y) : x ∈ Q.actual := by
  have hh : Q.h y = 1 := by
    rw [← M.H_incl y, ← hy, map_add, hz.1, M.H_incl, Q.old v hv, add_zero]
  have hy0 : 0 < Q.h y := zero_lt_one.trans_eq hh.symm
  have hp : Q.proj y = x := by
    apply M.separates
    ext p
    have hc := Q.scale y p
    rw [hh, one_mul] at hc
    rw [← hc, ← M.L_incl y, ← hy, map_add, Pi.add_apply, hz.2, M.L_incl, Q.scale,
      Q.old v hv, zero_mul, add_zero]
  have hu : Q.R y ≤ S.F x := by
    rw [← M.G_incl y, ← hy]
    apply (M.subadd _ _).trans
    rw [hm, M.G_incl, hv, add_zero]
  refine ⟨y, hy0, hp, le_antisymm ?_ ?_⟩
  · rwa [hh, div_one]
  · rw [← hp]
    exact Q.lower _ hy0

theorem subset_actual {I : Set X} (hs : M.saturated I) (hm : M.minima I) :
    I ⊆ Q.actual := by
  intro x hx
  obtain ⟨z, hz, he⟩ := hm x hx
  obtain ⟨y, u, v, _, hv, h⟩ := hs x hx z hz
  obtain ⟨w, hw⟩ := M.add_mem y u
  exact M.actual_of_shift hz he hv (h.trans hw.symm)

theorem dense_actual {I : Set X} (hi : Dense I) (hs : M.saturated I) (hm : M.minima I) :
    Dense Q.actual :=
  hi.mono (M.subset_actual hs hm)

/-- The common conclusions on the full and actual profiles. No closedness
of the actual locus is assumed, and only the full profile is asserted to
be right-continuous. -/
theorem reduction [CompactSpace X] [Nonempty X] [ProperSpace E]
    {I : Set X} (hi : Dense I) (hs : M.saturated I) (hm : M.minima I) :
    I ⊆ Q.actual ∧ (∀ x ∈ Q.actual, 0 < S.F x) ∧
    (∀ p, Q.feasible p ↔ S.Supports p) ∧
    (∃ x, (∀ z, S.F x ≤ S.F z) ∧ IsGLB Q.ratios (S.F x)) ∧
    (Q.dominates Q.h ↔ ∃ b > 0, ∀ x, b ≤ S.F x) ∧
    (Q.stable ↔ ∃ τ > 0, ∀ t, 0 ≤ t → t ≤ τ → Q.actualProfile t = 0) ∧
    (∀ t, Q.newHeights t = S.heights Q.actual t ∧
      Q.actualProfile t = S.profile Q.actual t ∧
      Q.actualProfile t ≤ S.omega t ∧ ContinuousWithinAt S.omega (Ici t) t) := by
  have hd := M.dense_actual hi hs hm
  exact ⟨M.subset_actual hs hm, fun _ hx => Q.positive hx, Q.feasible_iff hd,
    Q.minimum hd, Q.dominates_h_iff hd, Q.stability_iff hd, fun t =>
      ⟨Q.newHeights_eq hd t, Q.actualProfile_eq hd t, Q.actualProfile_le hd t, S.omega_right t⟩⟩

end Ambient
end ContactProfiles.QuotientData

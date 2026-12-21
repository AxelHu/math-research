import JointRank.Widths
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Joint ranks from actual linear images

The rapidly truncated factors supply arbitrary subspaces V_i of the
output. A fixed linear map T supplies the remaining input block. The
number of surviving input directions is the rank of T modulo the exposed
output subspace, including when T has a kernel.
-/

open Finset Module

noncomputable section

namespace JointRank

variable {K E X A : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [AddCommGroup X] [Module K X]

/-- Output rank of the directions supplied by J. -/
def partialRank (V : A → Submodule K E) (J : Finset A) : ℕ :=
  finrank K (J.sup V : Submodule K E)

/-- Joint output rank after adding the distinguished input map. -/
def jointRank (V : A → Submodule K E) (T : X →ₗ[K] E) (J : Finset A) : ℕ :=
  finrank K (J.sup V ⊔ LinearMap.range T : Submodule K E)

variable [FiniteDimensional K E]

theorem rank_difference (S P : Submodule K E) :
    finrank K (S ⊔ P : Submodule K E) - finrank K S =
      finrank K P - finrank K (S ⊓ P : Submodule K E) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S P
  omega

theorem quotient_rank (S P : Submodule K E) :
    finrank K (P.map S.mkQ) =
      finrank K P - finrank K (S ⊓ P : Submodule K E) := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.mkQ.comp P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq P (LinearMap.ker _), LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm P S] at h
  omega

theorem jointRank_sub_partial (V : A → Submodule K E) (T : X →ₗ[K] E) (J : Finset A) :
    jointRank V T J - partialRank V J =
      finrank K (LinearMap.range ((J.sup V).mkQ.comp T)) := by
  rw [jointRank, partialRank, LinearMap.range_comp, rank_difference, quotient_rank]

theorem partialRank_mono (V : A → Submodule K E) : Monotone (partialRank V) :=
  fun _ _ h => Submodule.finrank_mono (Finset.sup_mono (f := V) h)

theorem residue_antitone (V : A → Submodule K E) (T : X →ₗ[K] E) :
    Antitone (fun J => jointRank V T J - partialRank V J) := by
  intro J J' h
  simp only [partialRank, jointRank, rank_difference]
  exact Nat.sub_le_sub_left
    (Submodule.finrank_mono (inf_le_inf_right _ (Finset.sup_mono (f := V) h))) _

/-- A nonzero covector killing each active output subspace suffices for
the strict terminal rank condition. -/
theorem partialRank_lt_of_annihilator (V : A → Submodule K E) (J : Finset A)
    (ξ : E →ₗ[K] K) (hξ : ξ ≠ 0) (hV : ∀ i ∈ J, V i ≤ LinearMap.ker ξ) :
    partialRank V J < finrank K E := by
  have hs : J.sup V < ⊤ :=
    lt_of_le_of_lt (Finset.sup_le hV)
      (lt_top_iff_ne_top.mpr (fun h => hξ (LinearMap.ker_eq_top.mp h)))
  simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hs

variable [FiniteDimensional K X]

theorem rankTable_of_linear (V : A → Submodule K E) (T : X →ₗ[K] E) :
    RankTable (finrank K X) (finrank K E) (partialRank V) (jointRank V T) where
  output_mono := partialRank_mono V
  output_le J := Submodule.finrank_le (J.sup V)
  output_joint _ := Submodule.finrank_mono (le_sup_left : _ ≤ (_ ⊔ T.range : Submodule K E))
  residue_anti := residue_antitone V T
  residue_le J := by
    rw [jointRank_sub_partial]
    exact LinearMap.finrank_range_le _

variable [Fintype A]

/-- No rank or width assumptions remain in this link to the real flag. -/
theorem linear_flag (V : A → Submodule K E) (T : X →ₗ[K] E) (u : A → ℝ) (L : ℝ) :
    ContinuousFlag
      (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L)
      (outputWidths (finrank K E) (partialRank V) u L) u L
      (partialRank V) (jointRank V T) :=
  (rankTable_of_linear V T).flag u L

theorem linear_discrete_flag (V : A → Submodule K E) (T : X →ₗ[K] E) (u : A → ℕ) (N : ℕ) :
    Realizes
      (natInputs (finrank K X) (partialRank V) (jointRank V T) u N)
      (natOutputs (finrank K E) (partialRank V) u N) u N
      (partialRank V) (jointRank V T) :=
  (rankTable_of_linear V T).discrete_flag u N

/-- Identifies the numerical count with the actual quotient rank at each layer. -/
theorem remaining_eq_quotient (V : A → Submodule K E) (T : X →ₗ[K] E) (u : A → ℝ)
    {x L : ℝ} (hx : x ∈ Set.Ioc 0 L) :
    realRemaining (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L) x =
      finrank K (LinearMap.range (((realRemoved u x).sup V).mkQ.comp T)) := by
  rw [← jointRank_sub_partial, (linear_flag V T u L).joint x hx, Nat.add_sub_cancel_left]

variable [DecidableEq A]

/-- Full numerical lower bound starting from finite-dimensional spaces,
the actual output subspaces, and the input linear map. -/
theorem linear_bound (V : A → Submodule K E) (T : X →ₗ[K] E)
    (t : ℝ) (s : A → ℝ) {u : A → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hu : ∀ i, u i ∈ Set.Icc 0 L) :
    L * (subsets A).inf' (subsets_nonempty A)
      (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
      realPaid (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L)
        (outputWidths (finrank K E) (partialRank V) u L) t s u L
        (realCut (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L) t L) :=
  (rankTable_of_linear V T).real_bound t s hL hu

theorem linear_annular_bound (V : A → Submodule K E) (T : X →ₗ[K] E)
    (t : ℝ) (s : A → ℝ) {u : A → ℝ} {L : ℝ}
    (hL : 0 < L) (hu : ∀ i, u i ∈ Set.Icc 0 L)
    (ξ : E →ₗ[K] K) (hξ : ξ ≠ 0) (hV : ∀ i, u i < L → V i ≤ LinearMap.ker ξ) :
    ∃ hF : (annular (finrank K E) (partialRank V)).Nonempty,
      L * (annular (finrank K E) (partialRank V)).inf' hF
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
        realPaid (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L)
          (outputWidths (finrank K E) (partialRank V) u L) t s u L
          (realCut (inputWidths (finrank K X) (partialRank V) (jointRank V T) u L) t L) :=
  (rankTable_of_linear V T).real_annular t s hL hu
    (partialRank_lt_of_annihilator V _ ξ hξ (fun i hi => hV i (mem_filter.mp hi).2))

end JointRank

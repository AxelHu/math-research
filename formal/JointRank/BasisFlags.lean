import JointRank.Frames

/-!
# Flag estimates with the actual basis vectors

The output basis is adapted to the exposed subspaces. The input basis is
adapted to their inverse images. At every threshold the surviving input
vectors map to a basis of the quotient image.
-/

open Finset Module Submodule

noncomputable section

namespace JointRank

variable {K E X A : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [AddCommGroup X] [Module K X]

def outputTable (V : A → Submodule K E) (J : Finset A) : Submodule K E := J.sup V

def inputTable (V : A → Submodule K E) (T : X →ₗ[K] E) (J : Finset A) : Submodule K X :=
  (J.sup V).comap T

theorem outputTable_mono (V : A → Submodule K E) : Monotone (outputTable V) :=
  fun _ _ h => Finset.sup_mono h

theorem inputTable_mono (V : A → Submodule K E) (T : X →ₗ[K] E) :
    Monotone (inputTable V T) :=
  fun _ _ h => Submodule.comap_mono (Finset.sup_mono (f := V) h)

/-- The actual input map modulo the active output range. -/
def modActive (V : A → Submodule K E) (T : X →ₗ[K] E) (J : Finset A) :
    X →ₗ[K] E ⧸ (J.sup V : Submodule K E) :=
  (J.sup V).mkQ.comp T

theorem ker_modActive (V : A → Submodule K E) (T : X →ₗ[K] E) (J : Finset A) :
    LinearMap.ker (modActive V T J) = inputTable V T J := by
  rw [modActive, LinearMap.ker_comp, Submodule.ker_mkQ]
  rfl

variable [Fintype A] [FiniteDimensional K E] [FiniteDimensional K X]

/-- Both finite pools can be fixed before specifying the truncation scales. -/
theorem common_bases (V : A → Submodule K E) (T : X →ₗ[K] E) :
    ∃ (G : Set X) (H : Set E), G.Finite ∧ H.Finite ∧ ∀ u : A → ℝ,
      ∃ (C : Set X) (F : Set E), C ⊆ G ∧ F ⊆ H ∧
        Adapted (flagSet (inputTable V T) u) C ∧ Adapted (flagSet (outputTable V) u) F := by
  obtain ⟨G, hG, hg⟩ := uniform_bases (inputTable_mono V T)
  obtain ⟨H, hH, hh⟩ := uniform_bases (outputTable_mono V)
  refine ⟨G, H, hG, hH, ?_⟩
  intro u
  obtain ⟨C, hc, hC⟩ := hg u
  obtain ⟨F, hf, hF⟩ := hh u
  exact ⟨C, F, hc, hf, hC, hF⟩

variable {V : A → Submodule K E} {T : X →ₗ[K] E} {u : A → ℝ} {L x : ℝ}
  {C : Set X} {F : Set E} [Fintype C] [Fintype F]

omit [FiniteDimensional K E] [FiniteDimensional K X] in
theorem active_inputs (V : A → Submodule K E) (T : X →ₗ[K] E)
    (hx : x ∈ Set.Ioc 0 L) :
    univ.filter (fun v : C => x ≤ basisWidth (inputTable V T) u L C v) =
      outside C (LinearMap.ker (modActive V T (realRemoved u x))) := by
  rw [ker_modActive, basisWidth_outside (inputTable_mono V T) hx]

omit [FiniteDimensional K E] [FiniteDimensional K X] in
theorem active_outputs_span (hF : Adapted (flagSet (outputTable V) u) F)
    (hx : x ∈ Set.Ioc 0 L) :
    span K (Set.range
      (fun v : realRemoved (basisWidth (outputTable V) u L F) x => ((v : F) : E))) =
      outputTable V (realRemoved u x) := by
  rw [basisWidth_inside (outputTable_mono V) hx]
  exact hF.inside_span ⟨x, rfl⟩

omit [FiniteDimensional K E] in
theorem active_inputs_independent (hC : Adapted (flagSet (inputTable V T) u) C)
    (hx : x ∈ Set.Ioc 0 L) :
    LinearIndependent K (fun v :
      univ.filter (fun v : C => x ≤ basisWidth (inputTable V T) u L C v) =>
        modActive V T (realRemoved u x) ((v : C) : X)) := by
  rw [active_inputs V T hx]
  apply hC.image_independent
  rw [ker_modActive]
  exact ⟨x, rfl⟩

omit [FiniteDimensional K E] [FiniteDimensional K X] in
theorem active_inputs_span (hC : Adapted (flagSet (inputTable V T) u) C)
    (hx : x ∈ Set.Ioc 0 L) :
    span K (Set.range (fun v :
      univ.filter (fun v : C => x ≤ basisWidth (inputTable V T) u L C v) =>
        modActive V T (realRemoved u x) ((v : C) : X))) =
      LinearMap.range (modActive V T (realRemoved u x)) := by
  rw [active_inputs V T hx]
  exact hC.image_span _

omit [FiniteDimensional K E] in
theorem active_inputs_count (hC : Adapted (flagSet (inputTable V T) u) C)
    (hx : x ∈ Set.Ioc 0 L) :
    realRemaining (basisWidth (inputTable V T) u L C) x =
      finrank K (LinearMap.range (modActive V T (realRemoved u x))) := by
  rw [realRemaining, active_inputs V T hx]
  apply hC.image_card
  rw [ker_modActive]
  exact ⟨x, rfl⟩

/-- The common bases themselves supply the widths required by the exact bound. -/
theorem basis_flag (hC : Adapted (flagSet (inputTable V T) u) C)
    (hF : Adapted (flagSet (outputTable V) u) F) (L : ℝ) :
    ContinuousFlag (basisWidth (inputTable V T) u L C) (basisWidth (outputTable V) u L F)
      u L (partialRank V) (jointRank V T) := by
  constructor
  · intro x hx
    exact (hF.realLost_eq (outputTable_mono V) hx).symm
  · intro x hx
    rw [active_inputs_count hC hx, modActive, ← jointRank_sub_partial,
      Nat.add_sub_of_le ((rankTable_of_linear V T).output_joint _)]

variable [DecidableEq A]

theorem basis_bound (hC : Adapted (flagSet (inputTable V T) u) C)
    (hF : Adapted (flagSet (outputTable V) u) F) (t : ℝ) (s : A → ℝ)
    (hL : 0 ≤ L) (hu : ∀ i, u i ∈ Set.Icc 0 L) :
    L * (subsets A).inf' (subsets_nonempty A)
      (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
      realPaid (basisWidth (inputTable V T) u L C) (basisWidth (outputTable V) u L F)
        t s u L (realCut (basisWidth (inputTable V T) u L C) t L) := by
  have h := real_all_bound t s hL (fun i => (basisWidth_bounds _ u hL C i).1)
    (basisWidth_bounds _ u hL F) hu (basis_flag hC hF L)
  rwa [hC.card] at h

theorem basis_annular (hC : Adapted (flagSet (inputTable V T) u) C)
    (hF : Adapted (flagSet (outputTable V) u) F) (t : ℝ) (s : A → ℝ)
    (hL : 0 < L) (hu : ∀ i, u i ∈ Set.Icc 0 L)
    (hproper : partialRank V (realRemoved u L) < finrank K E) :
    ∃ hne : (annular (finrank K E) (partialRank V)).Nonempty,
      L * (annular (finrank K E) (partialRank V)).inf' hne
        (charge (finrank K X) t s (partialRank V) (jointRank V T)) ≤
        realPaid (basisWidth (inputTable V T) u L C) (basisWidth (outputTable V) u L F)
          t s u L (realCut (basisWidth (inputTable V T) u L C) t L) := by
  have hne : (annular (finrank K E) (partialRank V)).Nonempty :=
    ⟨realRemoved u L, (mem_annular _ _ _).mpr hproper⟩
  have hactive : ∀ x, x ∈ Set.Ioc 0 L → realRemoved u x ∈ annular (finrank K E) (partialRank V) :=
    fun x hx => (mem_annular _ _ _).mpr
      ((partialRank_mono V (realRemoved_mono u hx.2)).trans_lt hproper)
  have h := real_min_bound t s hL.le (fun i => (basisWidth_bounds _ u hL.le C i).1)
    (basisWidth_bounds _ u hL.le F) hu (basis_flag hC hF L) hne hactive
  rw [hC.card] at h
  exact ⟨hne, h⟩

end JointRank

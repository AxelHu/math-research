import PhaseDetection.GlueFibers
import Mathlib.Data.Fintype.Pi

/-!
# The common kernel and the detection order

Use all balanced tables to define the kernel. Requiring an explicit
permutation witness per column is equivalent to testing both permutations,
since the same permutation may be used twice. We do not identify the
kernel with a span of quadratic forms.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {Q R : QuadraticForm F V} {n : ℕ}

/-- Additivity for inputs with disjoint readout supports. -/
def Hidden (L : J → V →ₗ[F] F) (Q : QuadraticForm F V) : Prop :=
  ∀ x y, (∀ j, L j x * L j y = 0) → Q (x + y) = Q x + Q y

theorem Hidden.sub_smul (hr : Hidden L R) (hq : Hidden L Q) (u : F) :
    Hidden L (R - u • Q) := by
  intro x y hs
  simp only [QuadraticMap.sub_apply, QuadraticMap.smul_apply, hr x y hs, hq x y hs,
    smul_add]
  abel

/-- Vanishing on the balanced tables of at most n rows. -/
def Vanishes (L : J → V →ₗ[F] F) (n : ℕ) (Q : QuadraticForm F V) : Prop :=
  ∀ k ≤ n, ∀ (π : J → Equiv.Perm (Fin k)) (X Y : Fin k → V),
    Match L π π X Y → defect Q X Y = 0

/-- The kernel of all balanced tables, with no row bound. -/
def Invisible (L : J → V →ₗ[F] F) (Q : QuadraticForm F V) : Prop :=
  ∀ n, Vanishes L n Q

/-- A sufficient order to detect every hidden direction outside the kernel. -/
def Complete (L : J → V →ₗ[F] F) (n : ℕ) : Prop :=
  ∀ Q, Hidden L Q → Vanishes L n Q → Invisible L Q

theorem Vanishes.mono {m : ℕ} (he : Vanishes L n Q) (hm : m ≤ n) :
    Vanishes L m Q :=
  fun k hk => he k (hk.trans hm)

theorem Vanishes.defect_zero (he : Vanishes L n Q) {k : ℕ} (hk : k ≤ n)
    {π τ : J → Equiv.Perm (Fin k)} {X Y : Fin k → V} (hm : Match L π τ X Y) :
    defect Q X Y = 0 :=
  he k hk π X Y (fun j i => ⟨(hm j i).1, (hm j i).1⟩)

/-- Restriction to all probe coefficients gives exactly the same kernel
on hidden forms, with no increase in order. -/
theorem vanishes_iff_available [Fintype J]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) (hq : Hidden L Q) :
    Vanishes L n Q ↔ ∀ a, Available L n a → a Q = 0 := by
  constructor
  · rintro h a ⟨k, hk, ⟨P⟩⟩
    rw [← P.eval Q]
    exact h.defect_zero hk P.valid
  · intro h k hk π X Y hm
    by_contra hne
    obtain ⟨a, P, _, ha, _⟩ := probe_of_detection L Q π π hinj hq ⟨X, Y, hm, hne⟩
    exact ha (h a ⟨k, hk, ⟨P⟩⟩)

/-- This direction is purely linear algebra and uses no finiteness
assumption on the field or the vector space. -/
theorem vanishes_sub_smul_of_scale [Fintype J]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hq : Hidden L Q) (hr : Hidden L R) {u : F}
    (hs : ∀ a, Available L n a → a R = u * a Q) :
    Vanishes L n (R - u • Q) := by
  rw [vanishes_iff_available hinj (hr.sub_smul hq u)]
  intro a ha
  have eq := hs a ha
  obtain ⟨_, _, ⟨P⟩⟩ := ha
  obtain ⟨f, hf⟩ := P.linear
  rw [← hf, map_sub, map_smul, smul_eq_mul, hf, hf, eq, sub_self]

variable [Fintype V] [Fintype F]

/-- A finite order always exists, including when all forms are invisible.
This uses finiteness of the function space, without a dimension calculation. -/
theorem exists_complete (L : J → V →ₗ[F] F) : ∃ n, Complete L n := by
  classical
  haveI : Finite (QuadraticForm F V) := Finite.of_injective
    (fun Q : QuadraticForm F V => (Q : V → F)) (fun _ _ he => DFunLike.coe_injective he)
  letI := Fintype.ofFinite (QuadraticForm F V)
  have one (Q : QuadraticForm F V) : ∃ m, Vanishes L m Q → Invisible L Q := by
    by_cases hi : Invisible L Q
    · exact ⟨0, fun _ => hi⟩
    unfold Invisible at hi
    push Not at hi
    obtain ⟨m, hm⟩ := hi
    exact ⟨m, fun h => (hm h).elim⟩
  choose m hm using one
  refine ⟨Finset.univ.sup m, fun Q _ h => hm Q (h.mono ?_)⟩
  exact Finset.le_sup (f := m) (Finset.mem_univ Q)

/-- The least sufficient order. -/
noncomputable def detectionOrder (L : J → V →ₗ[F] F) : ℕ := by
  classical
  exact Nat.find (exists_complete L)

theorem detectionOrder_complete (L : J → V →ₗ[F] F) : Complete L (detectionOrder L) := by
  classical
  exact Nat.find_spec (exists_complete L)

theorem detectionOrder_le (hn : Complete L n) : detectionOrder L ≤ n := by
  classical
  exact Nat.find_min' (exists_complete L) hn

end PhaseDetection.Glue

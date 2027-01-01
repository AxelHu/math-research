import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

/-- A vector lies in a finite arrangement if it belongs to one member. -/
def covered (F : Set (Submodule ℝ V)) : Set V := {v | ∃ W ∈ F, v ∈ W}

def Strong (T : I → V →ₗ[ℝ] V) : Prop :=
  ∀ F : Set (Submodule ℝ V), F.Finite → (∀ W ∈ F, W ≠ ⊤) →
    (∀ i, Set.MapsTo (T i) (covered F) (covered F)) →
    ∀ v ∈ covered F, v = 0

/-- The intersection of all finite unions of subspaces that contain X. -/
def hull (X : Set V) : Set V :=
  {v | ∀ F : Set (Submodule ℝ V), F.Finite → X ⊆ covered F → v ∈ covered F}

theorem subset_hull (X : Set V) : X ⊆ hull X := by
  intro v hv F _ h
  exact h hv

theorem maps_hull {X : Set V} {B : V →ₗ[ℝ] V} (hb : Set.MapsTo B X X) :
    Set.MapsTo B (hull X) (hull X) := by
  intro v hv F fin hf
  have H : X ⊆ covered ((fun W => Submodule.comap B W) '' F) := by
    intro x hx
    obtain ⟨W,hW,hx'⟩ := hf (hb hx)
    exact ⟨W.comap B, ⟨W,hW,rfl⟩, hx'⟩
  obtain ⟨W,⟨U,hU,rfl⟩,hmem⟩ := hv _ (fin.image _) H
  exact ⟨U,hU,hmem⟩

variable [FiniteDimensional ℝ V]

/-- Split a subspace whenever a finite cover separates one of its vectors from X.
    Each new subspace has smaller dimension. -/
theorem decompose (X : Set V) (W : Submodule ℝ V) :
    ∃ F : Set (Submodule ℝ V), F.Finite ∧ X ∩ (W : Set V) ⊆ covered F ∧
      covered F ⊆ hull X := by
  classical
  suffices h : ∀ n : ℕ, ∀ U : Submodule ℝ V, Module.finrank ℝ U < n →
      ∃ F : Set (Submodule ℝ V), F.Finite ∧ X ∩ (U : Set V) ⊆ covered F ∧
        covered F ⊆ hull X from h _ W (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ hn => False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro U hn
    by_cases all : (U : Set V) ⊆ hull X
    · refine ⟨{U}, Set.finite_singleton U, ?_, ?_⟩
      · exact fun v h => ⟨U, rfl, h.2⟩
      · rintro v ⟨Y,hY,hv⟩
        have e : Y = U := hY
        subst Y
        exact all hv
    obtain ⟨x,hx,hbad⟩ := Set.not_subset.mp all
    change ¬ ∀ F : Set (Submodule ℝ V), F.Finite → X ⊆ covered F → x ∈ covered F at hbad
    push Not at hbad
    obtain ⟨F,hf,hX,hmiss⟩ := hbad
    have lower (W : F) : Module.finrank ℝ ↥(U ⊓ W.val) < n := by
      have lt : U ⊓ W.val < U := by
        refine lt_of_le_not_ge inf_le_left (fun le => ?_)
        exact hmiss ⟨W.val,W.property,(le hx).2⟩
      exact (Submodule.finrank_lt_finrank_of_lt lt).trans_le (Nat.le_of_lt_succ hn)
    choose G hG hsub hgood using fun W : F => ih _ (lower W)
    letI : Finite F := hf
    refine ⟨⋃ W : F, G W, Set.finite_iUnion hG, ?_, ?_⟩
    · rintro v ⟨hv,hU⟩
      obtain ⟨Y,hY,hy⟩ := hX hv
      obtain ⟨Z,hZ,hz⟩ := hsub ⟨Y,hY⟩ ⟨hv,hU,hy⟩
      exact ⟨Z,Set.mem_iUnion.mpr ⟨⟨Y,hY⟩,hZ⟩,hz⟩
    · rintro v ⟨Y,hY,hy⟩
      obtain ⟨W,hw⟩ := Set.mem_iUnion.mp hY
      exact hgood W ⟨Y,hw,hy⟩

end Irreducible
end FlagRecovery.Barrier

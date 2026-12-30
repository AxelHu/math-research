module

public import FourDimension.Rank

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


open Equiv

variable {G E : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup G]
  {D : Diagonal G} {s : G × G → Angle} {B : Pairing G}
  (O : I → G → E →ₗ[ℂ] E)
  (hi : ∀ i x, Function.Involutive (O i x))
  (hc : ∀ (i j : I), i ≠ j → ∀ x y, Function.Commute (O i x) (O j y))

def turn (i : I) (x : G) : E ≃ₗ[ℂ] E :=
  { O i x with
    invFun := O i x
    left_inv := hi i x
    right_inv := hi i x }

omit [AddCommGroup G] in
include hc in
lemma separate {i j : I} (h : i ≠ j) (x y : G) :
    Commute (turn O hi i x).toEquiv (turn O hi j y).toEquiv :=
  Perm.ext (hc i j h x y)

def frame : Frame G E where
  U i x := (turn O hi i 0).trans (turn O hi i x)
  norm i := Perm.ext (hi i 0)
  sites := by
    intro i j h x y
    have he := separate O hi hc h
    exact ((he x y).mul_right (he x 0)).mul_left ((he 0 y).mul_right (he 0 0))

lemma normalized_win {v : E} (hv : v ≠ 0)
    (hw : ∀ z, O 0 (D.questions 0 z) (O 1 (D.questions 1 z)
      (O 2 (D.questions 2 z) (O 3 (D.questions 3 z) v))) = cis (s z) • v) :
    v ∈ (frame O hi hc).solutions D (fun z => s z - s 0) := by
  let R := FourReverse.normalize (L := D.questions) (s := s) v (phaseAction E)
    phase_zero phase_add (phase_faithful hv) (fun i x => (turn O hi i x).toEquiv)
    (separate O hi hc) (fun t i x =>
      Perm.ext fun u => (map_smul (O i x) (cis t) u).symm) hw
  exact fun z => R.win z

lemma stable {S : Submodule ℂ E} {i : I} (hs : ∀ x, ∀ v ∈ S, O i x v ∈ S) :
    (frame O hi hc).Stable i S :=
  fun x => ⟨fun v hv => hs x _ (hs 0 v hv),fun v hv => hs 0 _ (hs x v hv)⟩

include hi hc in
/-- Dimension witness on the original state equation. -/
theorem necessary [Finite G] (hr : Represents D B s) {v : E} (hv : v ≠ 0)
    (hw : ∀ z, O 0 (D.questions 0 z) (O 1 (D.questions 1 z)
      (O 2 (D.questions 2 z) (O 3 (D.questions 3 z) v))) = cis (s z) • v)
    {S : Submodule ℂ E} [FiniteDimensional ℂ S] (i : I) (hm : v ∈ S)
    (hs : ∀ x, ∀ u ∈ S, O i x u ∈ S) : least D B ≤ Module.finrank ℂ S := by
  obtain ⟨B', hr', hb'⟩ := (frame O hi hc).cost i (stable O hi hc hs)
    ⟨v, hm, hv, normalized_win O hi hc hv hw⟩
  have hl : Local D (s - s) := by
    rw [sub_self]
    exact ⟨fun _ _ => 0, by simp⟩
  exact (least_le ((hr.equivalent_iff (add_constant hr')).mp hl)).trans hb'

end FourDimension

module

public import PriceRecordSingle.Projective

/-! Public finite-field interfaces for single readout stations.
The raw realization and the implication from a positive power to
two records do not require a normalized list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordArity

section General

open PhasePrices.RecordUnitary

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A] [Nonempty J]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}

theorem comparison_iff_erasure (hd : Erasure s) :
    Comparison r s f g ↔ ∃ (u : R → A ≃ B) (e : J → C ≃ D), Witnesses r s f g u e := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact comparison_iff (fun x y h => hd j x y (fun i _ => congrFun h i)) hd

theorem recover_action {U : R → Gate A B} {M : J → Gate C D} (h : Action r s f g U M)
    (hd : Erasure s) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ (u : R → A ≃ B) (e : J → C ≃ D),
      (∀ i, Follows (U i) (u i)) ∧ (∀ j, Follows (M j) (e j)) ∧ Witnesses r s f g u e := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact h.recover (fun x y hxy => hd j x y (fun i _ => congrFun hxy i)) hd ho

end General

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [Fintype X] [Fintype Y] {L : J → I → K} {f : Phase I X} {g : Phase I Y}

theorem realize_raw (h : Raw R L f g) : LU R L f g := by
  obtain ⟨u,e,hw⟩ := h
  have hh : Witnesses (observations L) (observations L) (value R f) (value R g) u e := hw
  obtain ⟨U,M,_,_,hg⟩ := realize hh
  exact ⟨U,M,action_iff.mpr hg⟩

theorem one_unrestricted (L : J → I → K) (f g : Phase I X) : LU (Fin 1) L f g := by
  apply realize_raw
  refine ⟨fun _ => Equiv.refl _,fun _ => Equiv.refl _,fun _ x => f x - g x,
    0,fun _ _ => rfl,fun x => ?_⟩
  simp

theorem realize_record (h : RecordEq L f g) : LU (Fin 2) L f g := by
  obtain ⟨P,Q,b,a,c,t,ht⟩ := h
  apply realize_raw
  apply Corrects.raw (P := ![P,Q]) (b := b)
  refine ⟨![a,c],fun j v => t j (v 0) (v 1),fun x => ?_⟩
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ht (x 0) (x 1)

theorem projective_iff_lu [Nonempty R] :
    Projective (observations L) (observations L) (value R f) (value R g) ↔ LU R L f g :=
  projective_iff

theorem repeated_iff {T : Type*} [Fintype T] [DecidableEq T]
    (n : Normalized L) {π : T → J} (hπ : Function.Surjective π) :
    Comparison (repeatColumns π (observations L)) (repeatColumns π (observations L))
      (value R f) (value R g) ↔ LU R L f g :=
  comparison_repeat hπ (separates n) (observations_erasure n)

theorem three_original [Finite K] [Nonempty J] (n : Normalized L)
    {i j k : R} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    LU R L f g ↔ OriginalLU L f g := by
  let _ : FiniteDimensional K X := Module.Finite.of_finite
  exact (lu_iff_raw n).trans ((raw_three n hij hki hkj).trans (original_iff_affine n).symm)

variable [Nonempty J] {a b : Code K I} [Fintype a.space] [Fintype b.space]

theorem two_label (n : Normalized L) :
    LU (Fin 2) L a.phase b.phase ↔ label L (code L a) = label L (code L b) :=
  (two n).trans (RecordUnitary.lu_iff_label n)

theorem lu_of_power {m : ℕ} (hm : 0 < m) (h : m • code L a = m • code L b) :
    LU (Fin 2) L a.phase b.phase :=
  realize_record (record_of_power (matching_law L) hm h)

end PhasePrices.RecordSingle

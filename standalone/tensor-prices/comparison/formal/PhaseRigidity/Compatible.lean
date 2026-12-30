module

public import PhaseRigidity.Piece
public import PhaseRigidity.Residual

@[expose] public section

/-!
# Centering a comparison

An affine translation in the target contributes only terms killed by
the normalized mixed difference. The centered change itself is not
assumed to be additive.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}

theorem phase_translate {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y] (q : Phase ι Y)
    (x y c : Y) :
    q.value (x+y+c) - q.value (x+c) - q.value (y+c) + q.value c = polar q.value x y := by
  have h := q.add_right c x y
  rw [polar_symm _ c,polar_symm _ c x,polar_symm _ c y] at h
  unfold polar at *
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add] at h
  rw [h]
  abel

theorem mixed_decomposition {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
    (q r : Phase ι Y) {T : Y → Y} (c x y : Y) (hz : T 0 = 0) (he : T (x+y) = T x + T y) :
    mixed (fun z => q.value z - r.value (T z + c)) x y =
      polar q.value x y - polar r.value (T x) (T y) := by
  rw [← phase_translate r _ _ c]
  simp only [mixed,polar,hz,he,q.origin,zero_add]
  abel

variable (q r : Phase ι (∀ v, X v))
variable [Fintype I] [Fintype V] [∀ v, Fintype (J v)]
variable (T : (I → ∀ v, X v) → I → ∀ v, X v)
variable (e : Sigma J → (I → ZMod p) → I → ZMod p)

structure Compatible : Prop extends Centered L T e where
  patch : ∃ h : Sigma J → (I → ZMod p) → A, ∀ x y, T (x+y) = T x + T y →
    polar (q.copies I).value x y - polar (r.copies I).value (T x) (T y) =
      ∑ j, mixed (h j) (columns L I j x) (columns L I j y)

variable {L q r T e}

theorem compatible_of_local (ht : Centered L T e) (c : I → ∀ v, X v)
    (h : Factors (columns L I) (fun x =>
      (q.copies I).value x - (r.copies I).value (T x + c))) : Compatible L q r T e := by
  obtain ⟨a,ha⟩ := h
  refine ⟨ht,a,fun x y he => ?_⟩
  rw [← mixed_decomposition _ _ c _ _ ht.zero he]
  dsimp only at ha
  simp only [mixed,polar,ha,columns_add,columns_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib]

variable [DecidableEq V]

theorem Compatible.cross (h : Compatible L q r T e) (hi : Function.Injective ι)
    (hs : Separates L) {v w : V} (hne : v ≠ w) (x : I → X v) (y : I → X w) :
    (q.copies I).form (piece X v x) (piece X w y) =
      (r.copies I).form (T (piece X v x)) (T (piece X w y)) := by
  obtain ⟨a,ha⟩ := h.patch
  apply hi
  rw [← Phase.eval,← Phase.eval,← sub_eq_zero,ha _ _ (h.disjoint hs hne x y)]
  refine Finset.sum_eq_zero fun ⟨u,j⟩ _ => ?_
  by_cases he : u = v
  · subst u
    rw [columns_piece_ne L hne,mixed_zero_right]
  rw [columns_piece_ne L he,mixed_zero_left]

end PhaseRigidity

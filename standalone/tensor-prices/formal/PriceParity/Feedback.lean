module
public import PriceParity.Transfer

@[expose] public section

/-!
# A characteristic-free identity for a crossed block

If A and B transfer to one another and have small image, then
H = A + B − B A is self-adjoint and small. Thus 1 − H is invertible
on an indecomposable nonquadratic factor. Its factorization as
(1 − B)(1 − A) is the feedback criterion.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {A B : End K X} {x : Route L U X}

lemma Central.neg_pair (hx : Central f x) (y : Route L U X) :
    polar f (-x) y = -polar f x y := by
  have h := hx (-x) y
  rw [neg_add_cancel,polar_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma Central.neg (hx : Central f x) : Central f (-x) := by
  intro u y
  have h := hx (u + -x) y
  rw [neg_add_cancel_right] at h
  rw [hx.neg_pair,h]
  abel

lemma Small.neg (ha : Small L f A) : Small L f (-A) :=
  ⟨fun x => (ha.act x).neg⟩

lemma Transfer.neg (h : Transfer L f f A B) (ha : Small L f A) (hb : Small L f B) :
    Transfer L f f (-A) (-B) := by
  constructor
  intro W _ _ x y
  have hn (a : End K X) (v : Route L W X) : post (-a) v = -post a v := rfl
  rw [hn,hn,(ha.act x).neg_pair,polar_symm f x,(hb.act y).neg_pair,
    polar_symm f (post B y),h.act x y]

lemma Transfer.feedback (h : Transfer L f f A B) (ha : Small L f A) (hb : Small L f B) :
    Transfer L f f (A+B-B*A) (A+B-B*A) ∧ Small L f (A+B-B*A) := by
  have hp : Small L f (B*A) := hb.comp A
  have hs := h.sum ha hb
  rw [sub_eq_add_neg]
  exact ⟨hs.add (h.symm.product.neg hp hp) hp.neg hp.neg,(ha.add hb).add hp.neg⟩

lemma idempotent_power {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨m,n,hne,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => a ^ i)
  obtain ⟨r,s,hrs,he⟩ : ∃ r s : ℕ, r < s ∧ a ^ r = a ^ s := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact ⟨m,n,hlt,h⟩
    exact ⟨n,m,hgt,h.symm⟩
  let d := s-r
  have hd : 0 < d := Nat.sub_pos_of_lt hrs
  have period (k : ℕ) (hk : r ≤ k) : a ^ (k+d) = a ^ k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_right_comm,show r+d = s by unfold d; omega,pow_add,← he,← pow_add]
  have repeat_period (k b : ℕ) (hk : r ≤ k) : a ^ (k + b*d) = a ^ k := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.succ_mul,← Nat.add_assoc,period _ (by omega),ih]
  have hd' := Nat.le_mul_of_pos_right (r+1) hd
  refine ⟨(r+1)*d,by omega,?_⟩
  rw [IsIdempotentElem,← pow_add,repeat_period _ (r+1) (by omega)]

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma end_finite [Finite X] : Finite (End K X) :=
  Finite.of_injective (fun f : End K X => (⇑f : X → X)) (fun _ _ h => LinearMap.ext (congrFun h))

lemma feedback_units [Finite X] (hn : IsNilpotent (A+B-B*A)) :
    IsUnit (1-A) ∧ IsUnit (1-B) := by
  have he : (1-B)*(1-A) = 1-(A+B-B*A) := by rw [sub_mul,one_mul,mul_sub,mul_one]; abel
  have hu := hn.isUnit_one_sub
  rw [← he,End.isUnit_iff] at hu
  have hi : Function.Injective (1-A : End K X) := by
    intro x y h
    apply hu.1
    rw [mul_apply_eq_comp,mul_apply_eq_comp,h]
  have hs : Function.Surjective (1-B : End K X) := by
    intro x
    obtain ⟨y,rfl⟩ := hu.2 x
    exact ⟨(1-A : End K X) y,rfl⟩
  exact ⟨(End.isUnit_iff _).mpr (Finite.injective_iff_bijective.mp hi),
    (End.isUnit_iff _).mpr (Finite.surjective_iff_bijective.mp hs)⟩

end
end PhasePrices.Parity

module
public import CommutingLifts.IntegralSelection
public import CommutingLifts.PlaneTransfer

/-!
# Reading selected monomials as integer interpolation certificates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial
open Equiv (Perm)

variable {n : ℕ}

abbrev Permutation (n : ℕ) := Perm (Fin n)
abbrev ListExp (n : ℕ) := Fin n → Exp₂

def horiz (z : ListExp n) : YExp n := Finsupp.equivFunOnFinite.symm fun i => (z i).1
def vert (z : ListExp n) : YExp n := Finsupp.equivFunOnFinite.symm fun i => (z i).2

@[simp] theorem horiz_apply (z : ListExp n) (i : Fin n) : horiz z i = (z i).1 := rfl
@[simp] theorem vert_apply (z : ListExp n) (i : Fin n) : vert z i = (z i).2 := rfl

def readEntry (T : Table n n ℤ) (σ : Permutation n) (z : ListExp n) : ℤ :=
  (T (horiz (z ∘ σ.symm)) σ.toEmbedding).coeff (vert (z ∘ σ.symm))

private theorem eq_exponents (σ : Permutation n) (z : ListExp n) (a r b s : YExp n) :
    ((horiz (z ∘ σ.symm) : Powers n) = exponents a b σ.toEmbedding ∧
      vert (z ∘ σ.symm) = exponents r s σ.toEmbedding) ↔
    z = fun j => (a (σ j), r (σ j)) + (b j, s j) := by
  constructor
  · rintro ⟨hx,hy⟩
    funext j
    have h₁ := congrFun hx (σ j)
    have h₂ := DFunLike.congr_fun hy (σ j)
    have hw (e : YExp n) : Finsupp.mapDomain σ.toEmbedding e (σ j) = e j :=
      Finsupp.mapDomain_apply_of_injective σ.injective e j
    simp only [horiz_apply, vert_apply, Function.comp_apply, Equiv.symm_apply_apply,
      exponents, add_apply, hw] at h₁ h₂
    exact Prod.ext h₁ h₂
  · rintro rfl
    constructor
    · funext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      simp only [horiz_apply, Function.comp_apply, Equiv.symm_apply_apply, exponents,
        add_apply, Prod.fst_add]
      exact congrArg (_ + ·) (Finsupp.mapDomain_apply_of_injective σ.injective _ j).symm
    · ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      simp only [vert_apply, Function.comp_apply, Equiv.symm_apply_apply, exponents,
        add_apply, Prod.snd_add]
      exact congrArg (_ + ·) (Finsupp.mapDomain_apply_of_injective σ.injective _ j).symm

theorem atom_read (a r b s : YExp n) (c : ℤ) (σ : Permutation n) (z : ListExp n) :
    readEntry (atom a r b s c) σ z =
    (Finsupp.single (fun j => (a (σ j), r (σ j)) + (b j, s j)) c) z := by
  have hh := eq_exponents σ z a r b s
  rw [readEntry, atom, Finsupp.single_apply]
  split
  next hx =>
    rw [coeff_monomial]
    simp only [hx, true_and] at hh
    simp only [hh]
  next hx =>
    rw [ite_eq_right (fun h => hx (hh.mpr h).1)]
    rfl

theorem Realized.expansion {T : Table n n ℤ} (ht : Realized T) :
    ∃ (k : ℕ) (a b : Fin k → ListExp n) (c : Fin k → ℤ),
    ∀ (σ : Permutation n) (z : ListExp n),
      (∑ l, Finsupp.single (fun j => a l (σ j) + b l j) (c l)) z = readEntry T σ z := by
  induction ht with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    intro σ z
    simp [readEntry]
  | term a r b s c =>
    refine ⟨1, fun _ i => (a i, r i), fun _ j => (b j, s j), fun _ => c, ?_⟩
    intro σ z
    rw [Fin.sum_univ_one]
    exact (atom_read a r b s c σ z).symm
  | @add P Q _ _ hP hQ =>
    obtain ⟨k, a, b, c, hp⟩ := hP
    obtain ⟨l, a', b', c', hq⟩ := hQ
    refine ⟨k+l, Fin.append a a', Fin.append b b', Fin.append c c', ?_⟩
    intro σ z
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, add_apply, hp σ z, hq σ z]
    rfl

end Plane

end
end CommutingLifts

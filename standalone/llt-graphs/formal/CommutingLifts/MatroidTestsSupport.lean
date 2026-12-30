module
public import CommutingLifts.MatroidTestsSystem
public import CommutingLifts.MatroidTestsBottom
public import CommutingLifts.CumulantsEuler

/-!
# Flat cut contractions force finite support and exactness below the number of parameters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains MvPolynomial

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P]
    (S : Slice K s d) (A : System K s I) (F : Flats s d P)

theorem avoids (a : P) (J : Ideal (Pol K d)) (hp : J.IsPrime)
    (h : ∀ i j, S.z i - S.z j ∈ J → F.label a i j) :
    F.scalar S A a ∉ J := by
  let E (i j : Clr s) := ¬ F.label a i j
  have hd : Factored S.z E (F.scalar S A a) := by
    apply Factored.prod
    intro b _
    apply (S.factors A _ _ _).orient
    intro i j hij
    left
    intro he
    apply hij.2
    rw [F.meet]
    exact ⟨hij.1, he⟩
  obtain ⟨L,hL,hd⟩ := hd
  intro hmem
  have hprod := J.mem_of_dvd hd hmem
  clear hd
  induction L with
  | nil => exact hp.one_notMem hprod
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons] at hprod
    rcases hp.mem_or_mem hprod with he | ht
    · exact hL e List.mem_cons_self (h _ _ he)
    · exact ih (fun a ha => hL a (List.mem_cons_of_mem _ ha)) ht

theorem nilpotent (t : Fin d) :
    ∃ n : ℕ, (F.diagram S A).complex.Killed (X t ^ n) := by
  let C := (F.diagram S A).complex
  change X t ∈ C.ann.radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hle,hp⟩
  by_contra ht
  obtain ⟨p,hsmall,hp'⟩ := S.small J t ht
  have hkill := F.killed S A (F.cover p hsmall)
  exact F.avoids S A (F.close p) J hp
    (fun i j h => F.gc.le_u_l p (hp' i j h)) (hle hkill)

theorem kill (k : ℕ) (hk : k < d) :
    ∃ n : ℕ, (F.diagram S A).complex.Killed
      ((flag (F.diagram S A).complex).x k ^ n) := by
  simpa only [flag, coords, dite_eq_left hk] using F.nilpotent S A ⟨k,hk⟩

theorem below : (F.diagram S A).complex.Below d :=
  (flag _).exact_below (F.kill S A)

end Flats

end MatroidTests

end
end CommutingLifts

import EvenCotangentTop

/-! The support assertion in elementary graph notation and the two
finite checks for preprint 204.  The final example applies the rank
bound to an injective system of restrictions satisfying the equations. -/
open Finset LineArrangementCutoff PlaneDiagonals EvenCotangentTop

section Graphs

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {a : ι → ℕ} {P : Graph ι → Prop} {t h q : ℕ}

example (hn : Fintype.card ι = t+h+2) (hh : 1 ≤ h) (ht : 4 ≤ t)
    (hq : 2*q+2 = t*t)
    (nonempty : ∃ g, P g)
    (loopless : ∀ {g}, P g → ∀ i, i ∉ g i)
    (symm : ∀ {g}, P g → ∀ i j, i ∈ g j → j ∈ g i)
    (lower : ∀ {g}, P g → ∀ i, 2*h+3 ≤ 2 * (g i).card)
    (positive : ∀ {g}, P g → ∀ i, 0 < a i → 2*h+3 + 2 * a i ≤ (g i).card)
    (total : ∀ {g}, P g → (∑ i, ((g i).card - 2 * (a i : ℤ))) =
      (Fintype.card ι : ℤ) * (Fintype.card ι - (1 : ℤ)) - 2 * q)
    (moves : ∀ {g i j}, P g → a i = 0 → i ≠ j → j ∉ g i → (g i).card < 2*h+3 →
      ∃ A : Finset ι, 2*h+3 ≤ (g i).card + A.card ∧ ∀ v ∈ A, ∃ y, P y ∧ Exchange g y i j v)
    (input : t = 6 → EightInput K a P h) :
    ∃ g i k, P g ∧ i ≠ k ∧ a i = 0 ∧ a k = 0 ∧
      let B := fun j => univ.erase j \ g j
      (B i).card = t - 1 ∧ (B k).card = t - 1 ∧ k ∉ B i ∧ i ∉ B k := by
  have R : Rules (2*h+3) a P := by
    refine ⟨nonempty, loopless, symm, lower, positive, ?_⟩
    intro g i j hg ha hij hn H hH
    obtain ⟨A, hc, he⟩ := moves hg ha hij hn (by omega)
    have hnot : ¬ A ⊆ g i ∩ H := fun h => by have := card_le_card h; omega
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hnot
    obtain ⟨y, hy, ex⟩ := he v hv
    exact ⟨y, v, hy, fun h => hv' (mem_inter.mpr ⟨ex.remove, h⟩), ex⟩
  have T : Total a P (topSum (Fintype.card ι) t) := by
    intro g hg
    refine (total hg).trans ?_
    unfold topSum
    have hq' : 2 * (q : ℤ) + 2 = (t : ℤ)*t := by exact_mod_cast hq
    omega
  exact (double_line hn hh ht R T input).blocks R hn

example (hn : Fintype.card ι = t+h+2) (hh : 1 ≤ h) (ht : 4 ≤ t) (hne : t ≠ 6)
    (R : Rules (2*h+3) a P) (T : Total a P (topSum (Fintype.card ι) t)) :
    PairFound a P h :=
  double_line_graph hn hh ht R T hne

end Graphs

open EvenCotangentTop.Paths

example : valid initial pathA = true ∧ valid initial pathB = true ∧
    finish initial pathA = finish initial pathB ∧ NoTriple sample ∧
    weight sample pathA ≠ weight sample pathB :=
  ⟨validA, validB, same, distinct, different⟩

example (value : State → ℚ) (L : LinearValues sample value) : value initial = 0 :=
  L.vanish different

open EvenCotangentTop.Seven

example : (equations.submatrix id keep).det = 1 := seven_determinant

example {R K V : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module K V]
    (M : Matrix (Fin 48) (Fin 63) R) (red : R →+* ZMod 7)
    (incl : R →+* K) (inj : Function.Injective incl)
    (hr : red.mapMatrix (M.submatrix id keep) = sevenMinor)
    (eval : V →ₗ[K] (Fin 63 → K)) (faithful : Function.Injective eval)
    (satisfies : ∀ v, (M.map incl).mulVecLin (eval v) = 0) :
    Module.finrank K V ≤ 15 := by
  let L := eval.codRestrict (LinearMap.ker (M.map incl).mulVecLin)
    (fun v => LinearMap.mem_ker.mpr (satisfies v))
  have hL : Function.Injective L :=
    fun _ _ h => faithful (congrArg Subtype.val h)
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans_eq
    (nullity_fifteen M red incl inj hr)

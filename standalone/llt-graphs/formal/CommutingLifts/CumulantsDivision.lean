module
public import CommutingLifts.CumulantsVariables
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Dividing in a free target and tracking difference factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Division

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- If the good rows of a target basis have determinant relatively
prime to b, divisibility of the values implies divisibility in that
basis. This uses relative primality, not a Bezout identity. -/
theorem adjugate [DecompositionMonoid R] (A : Matrix I I R) (b : R)
    (h : IsRelPrime b A.det) (x : I → R) (hv : ∀ i, b ∣ (A *ᵥ x) i) :
    ∃ z, x = b • z := by
  choose u hu using hv
  have he : A *ᵥ x = b • u := funext hu
  have hmul := congrArg (fun t => A.adjugate *ᵥ t) he
  change A.adjugate *ᵥ (A *ᵥ x) = A.adjugate *ᵥ (b • u) at hmul
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at hmul
  have hd : ∀ i, b ∣ x i := fun i =>
    h.dvd_of_dvd_mul_left ⟨(A.adjugate *ᵥ u) i, congrFun hmul i⟩
  choose z hz using hd
  exact ⟨z, funext hz⟩

/-- Simultaneous normalization at the level of a transition matrix. -/
theorem transition [DecompositionMonoid R] (A T : Matrix I I R) (b : R)
    (h : IsRelPrime b A.det) (hv : ∀ i j, b ∣ (A * T) i j) :
    ∃ U : Matrix I I R, T = b • U := by
  have hc : ∀ j, ∃ z, (fun i => T i j) = b • z := fun j =>
    adjugate A b h _ fun i => hv i j
  choose z hz using hc
  exact ⟨Matrix.of (fun i j => z j i), Matrix.ext fun i j => congrFun (hz j) i⟩

/-- In the other direction the determinant always clears the inverse. -/
theorem clear (A : Matrix I I R) (r : R) (h : A.det ∣ r) (x : I → R) :
    ∃ z, A *ᵥ z = r • x := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨A.adjugate *ᵥ (c • x), by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩

end Division


variable {α R : Type*} [CommRing R]

/-- Up to divisibility and orientation, the only factors required are
differences along pairs allowed by the relation. -/
def Factored (y : α → R) (E : α → α → Prop) (a : R) : Prop :=
  ∃ L : List (α × α), (∀ e ∈ L, E e.1 e.2) ∧ a ∣ (L.map fun e => y e.1 - y e.2).prod

namespace Factored

variable {y : α → R} {E : α → α → Prop} {a b : R}

theorem one : Factored y E (1 : R) :=
  ⟨[], fun _ h => (List.not_mem_nil h).elim, one_dvd _⟩

theorem edge {i j : α} (h : E i j) : Factored y E (y i - y j) := by
  refine ⟨[(i,j)], ?_, by simp⟩
  intro e he
  rw [List.mem_singleton] at he
  simpa only [he] using h

theorem dvd (hb : Factored y E b) (h : a ∣ b) : Factored y E a := by
  obtain ⟨L, hL, hd⟩ := hb
  exact ⟨L, hL, h.trans hd⟩

theorem mul (ha : Factored y E a) (hb : Factored y E b) : Factored y E (a*b) := by
  obtain ⟨L, hL, hl⟩ := ha
  obtain ⟨U, hU, hu⟩ := hb
  refine ⟨L ++ U, ?_, ?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hL e) (hU e)
  · rw [List.map_append, List.prod_append]
    exact mul_dvd_mul hl hu

theorem prod {ι : Type*} {f : ι → R} {s : Finset ι}
    (h : ∀ i ∈ s, Factored y E (f i)) : Factored y E (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Factored y E) (fun _ _ => mul) one h

theorem orient {F : α → α → Prop} (ha : Factored y E a)
    (h : ∀ i j, E i j → F i j ∨ F j i) : Factored y F a := by
  obtain ⟨L, hL, hd⟩ := ha
  apply Factored.dvd _ hd
  clear hd
  induction L with
  | nil => exact one
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons]
    apply Factored.mul _ (ih fun e' he => hL e' (List.mem_cons_of_mem _ he))
    rcases h _ _ (hL e List.mem_cons_self) with hi | hj
    · exact edge hi
    · exact (Factored.edge hj).dvd (by rw [← neg_sub (y e.1) (y e.2)]; exact dvd_neg.mpr dvd_rfl)

theorem nonzero [Nontrivial R] [NoZeroDivisors R] (ha : Factored y E a)
    (hy : Function.Injective y) (hne : ∀ i, ¬ E i i) : a ≠ 0 := by
  obtain ⟨L, hL, hd⟩ := ha
  apply ne_zero_of_dvd_ne_zero _ hd
  apply List.prod_ne_zero
  intro hz
  obtain ⟨⟨i,j⟩, he, heq⟩ := List.mem_map.mp hz
  have hij : i = j := hy (sub_eq_zero.mp heq)
  subst j
  exact hne i (hL _ he)

end Factored

end Cumulants

end
end CommutingLifts

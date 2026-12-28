module
public import CommutingLifts.ModularDefectComponents

/-!
# Equivalence with an ordered disjoint union of melting lollipops
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


variable {d : ℕ → ℕ} (hd : Shape n d)

include hd in
theorem passes_melting (ok : passes n d) : MeltingUnion n d := by
  intro l r hc
  have := hc.bound
  let A := (Icc l r).filter fun k => k = l ∨ 2 ≤ d k
  have ha : A.Nonempty :=
    ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hc.ordered⟩,Or.inl rfl⟩⟩
  let p := A.max' ha
  have hp : p ∈ A := max'_mem A ha
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hp).1
  refine ⟨p,hl,hr,?_,component_bound hd hc hl hr,?_⟩
  · intro i hi e
    have ho : 2 ≤ d p := (mem_filter.mp hp).2.resolve_left (by omega)
    have hprev := previous_full hd hc ok hl hr ho
    have hle := component_bound hd hc hi (le_trans e.le hr)
    by_cases g : i = p-1
    · rwa [g]
    have := hd.slope i (p-1) (by omega) (by omega)
    omega
  intro i hi e
  have := hc.inside i (by omega) e
  by_contra! h
  have hiA : i ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,e⟩,Or.inr (by omega)⟩
  exact hi.not_ge (le_max' A _ hiA)

include hd in
theorem melting_passes (ok : MeltingUnion n d) : passes n d := by
  intro k hk ht
  obtain ⟨l,r,hc,hl,hr⟩ := covering hd hk
  obtain ⟨p,_,_,clique,_,tail⟩ := ok l r hc
  have := component_bound hd hc hl hr
  have hj : k+2 ≤ p := by
    by_contra! e
    have := tail _ e hr
    omega
  rw [clique (k+1) (by omega) (by omega),clique k (by omega) (by omega)]
  omega

include hd in
theorem cost_zero : cost n d = 0 ↔ MeltingUnion n d :=
  (cost_test hd).trans ⟨passes_melting hd,melting_passes hd⟩

open Cumulants.Alternant

variable {h : Fin n → ℕ}

/-- Classification for a fixed shape. -/
theorem classification (hm : Monotone h) {lam : Fin m → ℕ}
    (hp : Antitone lam) (sz : ∑ i, lam i = n) :
    tableauSum lam h ≠ schurCoeff lam ((edges h).fillingSum m) ↔
    ¬MeltingUnion n (indegree h) ∧ Tableau.Nonhook lam := by
  rw [different hp hm sz]
  simp only [Ne, cost_zero (column_shape h)]

def testShape (n : ℕ) (i : Fin 2) := if i.val = 0 then n-2 else 2

theorem test_nonhook (hn : 4 ≤ n) :
    Antitone (testShape n) ∧ (∑ i, testShape n i) = n ∧ Tableau.Nonhook (testShape n) := by
  refine ⟨?_,?_,1,rfl,?_⟩
  · intro i j h
    unfold testShape
    split_ifs <;> omega
  · rw [Fin.sum_univ_two]
    simp [testShape]
    omega
  · simp [testShape]

theorem binary_test (hm : Monotone h) (hn : 4 ≤ n) :
    tableauSum (testShape n) h = schurCoeff (testShape n) ((edges h).fillingSum 2) ↔
      MeltingUnion n (indegree h) := by
  obtain ⟨hp,sz,hh⟩ := test_nonhook hn
  have he := classification hm hp sz
  exact not_iff_not.mp (he.trans (and_iff_left hh))

theorem universal (hm : Monotone h) :
    (∀ m (lam : Fin m → ℕ), Antitone lam → (∑ i, lam i) = n →
       tableauSum lam h = schurCoeff lam ((edges h).fillingSum m)) ↔
    MeltingUnion n (indegree h) := by
  constructor
  · intro h
    by_cases hn : 4 ≤ n
    · obtain ⟨hp,sz,_⟩ := test_nonhook hn
      exact (binary_test hm hn).mp (h 2 _ hp sz)
    exact passes_melting (column_shape _) (small (column_shape _) (by omega))
  intro h m p hp sz
  by_contra he
  exact ((classification hm hp sz).mp he).1 h

end Board

end ModularDefect

end
end CommutingLifts

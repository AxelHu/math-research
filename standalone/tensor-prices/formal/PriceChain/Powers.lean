module
public import PriceChain.Odd
public import PriceChain.Even

@[expose] public section

/-!
# Exact power separation for the two pencils

In characteristic two the penultimate power pairing is alternating
on the first side and nonalternating on the second. For a nonsquare
multiplier over a finite field the exact criterion is even parity.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [Fintype I]
    {A : Series K E} {P : End K E} {B : Series K X} {Q : End K X}
    {n : ℕ} {ν : K}

lemma Equivalent.pair (h : Equivalent A B) :
    Congruent (A 0) (A 1) (B 0) (B 1) :=
  ⟨h.choose,h.choose_spec 0,h.choose_spec 1⟩

lemma pair_equivalent (r : Regular A P n) (s : Regular B Q n)
    (h : Congruent (A 0) (A 1) (B 0) (B 1)) : Equivalent A B :=
  r.recover.trans ((h.extract n).trans s.recover.symm)

theorem no_power [CharP K 2] [Nonempty I] (hn : 2 ≤ n) :
    ¬ Congruent (copies I (base K n) 0) (copies I (base K n) 1)
      (copies I (twist K n) 0) (copies I (twist K n) 1) := by
  classical
  intro h
  obtain ⟨e,he⟩ := pair_equivalent ((base_regular K n).copies I)
    ((twist_regular K n).copies I) h
  let k := n-2
  have hk : k+2 ≤ n := by omega
  have hz (x : I → Vec K n) : copies I (base K n) k x x = 0 := by
    rw [copies_apply]
    apply sum_eq_zero
    intro i _
    rw [diag_base]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  let v : Vec K n := fun _ => 1
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x,hx⟩ := e.surjective (Pi.single i v)
  have hh := he k x x
  rw [hx,hz,copies_apply,sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same,
    diag_twist v hk] at hh
  · exact one_ne_zero ((one_pow 2).symm.trans hh)
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,map_zero]

theorem power_iff_even [Finite K] (hn : 0 < n) (hv : ¬ IsSquare ν) :
    Congruent (copies I (base K n) 0) (copies I (base K n) 1)
      (copies I (ν • base K n) 0) (copies I (ν • base K n) 1) ↔
      Even (Fintype.card I) := by
  have hnz : ν ≠ 0 := fun h => hv (h ▸ IsSquare.zero)
  constructor
  · intro h
    rw [copies_scale] at h
    have r := (base_regular K n).copies I
    obtain ⟨e,he⟩ := pair_equivalent r (r.scale hnz) h
    by_contra heven
    have ho : Odd (finrank K (I → K)) := by rw [finrank_pi]; exact Nat.not_even_iff_odd.mp heven
    exact hv ((manyLeading K I hn).bare ho e.toLinearMap (he (n-1)))
  exact fun he => (even_scale (base K n) hnz he).pair

end
end PhasePrices.Chain

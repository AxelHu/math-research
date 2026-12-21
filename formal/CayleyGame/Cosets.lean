import CayleyGame.Cycle

/-! # Trace from a cyclic quotient gives the Cayley incidence vector -/

namespace CayleyGame

open Row

variable {H : Type*} [Group H] (N : Subgroup H) [N.Normal]

lemma transversal {T : Type*} (a : T → H)
    (ha : Function.Bijective (fun i => QuotientGroup.mk' N (a i))) :
    Function.Bijective (fun p : T × N => p.2.val * a p.1) := by
  have hn (n : N) : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.2
  constructor
  · rintro ⟨i, n⟩ ⟨j, m⟩ h
    change n.val * a i = m.val * a j at h
    have he := congrArg (QuotientGroup.mk' N) h
    rw [map_mul, map_mul, hn, hn, one_mul, one_mul] at he
    have : i = j := ha.1 he
    subst j
    have : n = m := Subtype.ext (mul_right_cancel h)
    rw [this]
  · intro g
    obtain ⟨i, hi⟩ := ha.2 (QuotientGroup.mk' N g)
    change QuotientGroup.mk' N (a i) = _ at hi
    have hmem : g * (a i)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
        map_mul, map_inv, hi, mul_inv_cancel]
    exact ⟨(i, ⟨_, hmem⟩), inv_mul_cancel_right g _⟩

variable [Fintype H] [Fintype N]

lemma coset_sum {q : ℕ} (a : ℕ → H)
    (ha : Function.Bijective (fun i : Fin q => QuotientGroup.mk' N (a i))) (f : H → ℤ) :
    (∑ i ∈ Finset.range q, ∑ n : N, f (n.val * a i)) = ∑ h, f h := by
  let e := Equiv.ofBijective _ (transversal N (fun i : Fin q => a i) ha)
  rw [← Fin.sum_univ_eq_sum_range]
  have h := Equiv.sum_comp e f
  rw [Fintype.sum_prod_type] at h
  exact h

lemma cycle_trace {q : ℕ} {g : H}
    (hg : Function.Bijective (fun i : Fin q => QuotientGroup.mk' N (g ^ (i : ℕ))))
    (f : Row H → ℤ) :
    alternating (orbitSum N f) (cycle g q) = ∑ h, (f (E h) - f (O h)) := by
  have hi : Function.Bijective (fun i : Fin q => QuotientGroup.mk' N ((g ^ (i : ℕ))⁻¹)) := by
    simp only [map_inv]
    exact (Equiv.inv _).bijective.comp hg
  rw [cycle, pairs_value, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (coset_sum N (fun i => g ^ i) hg (fun h => f (E h)))
    (coset_sum N (fun i => (g ^ i)⁻¹) hi (fun h => f (O h)))

theorem cyclic_lift [IsCyclic (H ⧸ N)] :
    ∃ v : List (Row H), Cancels question v ∧
      Multiple (Fintype.card N ^ exponent N (Row H) (Fintype.card H)) v := by
  letI : Fintype (H ⧸ N) := Fintype.ofFinite _
  obtain ⟨g, hg, hq⟩ := generator N
  obtain ⟨v, hv, ht⟩ := transfer N (left_symmetries N) (cycle_cancels N hg.2 hq)
  refine ⟨v, hv, fun f => ?_⟩
  rw [ht, cycle_trace N hg f, Nat.cast_pow]

end CayleyGame

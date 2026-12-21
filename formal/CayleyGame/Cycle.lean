import CayleyGame.Reflection
import CayleyGame.Table

/-!
# A freely cancelling list on a cyclic factor

At player a, split at the index of the image of a. Each of the two
intervals cancels by a reflection. This includes the trivial quotient.
-/

namespace CayleyGame

open Row

variable {H : Type*} [Group H] (N : Subgroup H) [N.Normal]

/-- Use a single group element g whose image generates the quotient. -/
lemma generator [Fintype (H ⧸ N)] [IsCyclic (H ⧸ N)] :
    ∃ g : H, Function.Bijective
      (fun i : Fin (Fintype.card (H ⧸ N)) => QuotientGroup.mk' N (g ^ (i : ℕ))) ∧
        (QuotientGroup.mk' N g) ^ Fintype.card (H ⧸ N) = 1 := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H ⧸ N)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N a
  rw [Nat.card_eq_fintype_card] at ha
  refine ⟨g, ?_, by rw [← ha, pow_orderOf_eq_one]⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_fin _⟩
  intro i j he
  simp only [map_pow] at he
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (x := QuotientGroup.mk' N g)
    (by rw [Set.mem_Iio, ha]; exact i.isLt) (by rw [Set.mem_Iio, ha]; exact j.isLt) he

def cycle (g : H) (q : ℕ) : List (Row H) :=
  pairs (fun i => E (g ^ i)) (fun i => O ((g ^ i)⁻¹)) 0 q

theorem cycle_cancels {q : ℕ} {g : H}
    (hg : Function.Surjective (fun i : Fin q => QuotientGroup.mk' N (g ^ (i : ℕ))))
    (hq : (QuotientGroup.mk' N g) ^ q = 1) :
    OrbitWord N question (cycle g q) := by
  intro a
  let f := QuotientGroup.mk' N
  obtain ⟨t, ht⟩ := hg (f a)
  change f (g ^ (t : ℕ)) = f a at ht
  rw [map_pow] at ht
  let C := fun x y => ∃ u : N, question a (u • x) = question a y
  have he (i j : ℕ) (h : i+j = t.val ∨ i+j = t.val + q) :
      f (question a (E (g ^ i))) = f (question a (O ((g ^ j)⁻¹))) := by
    simp only [question, map_pow, map_mul, map_inv]
    rw [eq_inv_mul_iff_mul_eq, ← pow_add, add_comm j i]
    rcases h with h | h
    · rw [h, ht]
    · rw [h, pow_add, ht, show f g ^ q = 1 from hq, mul_one]
  have block (s n : ℕ) (h : s+s+n = t.val+1 ∨ s+s+n = t.val+q+1) :
      Erases C (pairs (fun i => E (g ^ i)) (fun i => O ((g ^ i)⁻¹)) s n) := by
    apply reflection
    · intro i j hij
      exact same_coset (he i j (by omega))
    · intro i j hij
      exact same_coset (he j i (by omega)).symm
  unfold cycle
  rw [show q = (t.val+1) + (q-(t.val+1)) by omega, pairs_append]
  exact (block _ _ (by omega)).append (block _ _ (by omega))

end CayleyGame

import CayleyGame.Balance
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-!
# A cyclic character from the integral second-order test

An involution doubles its ordered-pair total to n k². If the total
vanished modulo n, k² would be even. This avoids choosing one
representative from each two-cycle and handles all finite groups.
-/

namespace CayleyGame

variable {H : Type*} [Group H] [Fintype H] {k : ℤ}

namespace PairSystem

variable (S : PairSystem H k)

def rowTotal (i : H) := ∑ u, S.B i u

def diagonal (d : H) := ∑ u, S.D u (d*u)

lemma diagonal_eq (i d : H) (hd : d ≠ 1) :
    S.diagonal d = (Fintype.card H : ℤ) * (k ^ 2 - S.A i (d*i)) -
      S.rowTotal i + S.rowTotal (d*i) := by
  calc
    _ = ∑ u, (k ^ 2 - S.A i (d*i) - S.B i (d*u) + S.B (d*i) u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      linear_combination S.cross i u d hd
    _ = _ := by
      have he : ∑ u, S.B i (d*u) = ∑ u, S.B i u := Equiv.sum_comp (Equiv.mulLeft d) (S.B i)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, he]
      rfl

lemma diagonal_twice (d : H) (hd : d ≠ 1) (hs : d ^ 2 = 1) :
    2 * S.diagonal d = (Fintype.card H : ℤ) * k ^ 2 := by
  have he : ∑ u, S.D (d*u) (d*(d*u)) = S.diagonal d :=
    Equiv.sum_comp (Equiv.mulLeft d) (fun u => S.D u (d*u))
  have hx (u : H) : S.D u (d*u) + S.D (d*u) (d*(d*u)) = k ^ 2 := by
    rw [← mul_assoc, ← pow_two, hs, one_mul]
    exact S.odd_swap _ _ (by simpa [eq_comm] using hd)
  rw [two_mul, ← he]
  conv_lhs => lhs; rw [he, diagonal]
  rw [← Finset.sum_add_distrib]
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def residue (i : H) : ZMod (Fintype.card H) := S.rowTotal i

lemma increment (i d : H) (hd : d ≠ 1) :
    S.residue (d*i) - S.residue i = (S.diagonal d : ZMod (Fintype.card H)) := by
  unfold residue
  rw [S.diagonal_eq i d hd]
  push_cast
  rw [ZMod.natCast_self]
  ring

def character : H →* Multiplicative (ZMod (Fintype.card H)) :=
  MonoidHom.mk' (fun i => Multiplicative.ofAdd (S.residue i - S.residue 1)) (by
    intro d i
    change Multiplicative.ofAdd (S.residue (d*i) - S.residue 1) =
      Multiplicative.ofAdd ((S.residue d - S.residue 1) + (S.residue i - S.residue 1))
    congr 1
    by_cases hd : d = 1
    · simp [hd]
    have he := S.increment 1 d hd
    rw [mul_one] at he
    linear_combination S.increment i d hd - he)

lemma nontrivial_involution (hk : Odd k) (d : H) (hd : d ≠ 1) (hs : d ^ 2 = 1) :
    S.character d ≠ 1 := by
  intro h
  have hh : S.residue d - S.residue 1 = 0 := congrArg Multiplicative.toAdd h
  have he := S.increment 1 d hd
  rw [mul_one, hh] at he
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he.symm
  have hh' : (k ^ 2) = 2 * c := by
    apply mul_left_cancel₀ (show (Fintype.card H : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    rw [← S.diagonal_twice d hd hs, hc]
    ring
  exact (Int.not_even_iff_odd.mpr hk.pow) (even_iff_two_dvd.mpr ⟨c, hh'⟩)

include S in
theorem cyclic_sylow (hk : Odd k) (P : Sylow 2 H) : IsCyclic P := by
  let f := S.character.comp (P : Subgroup H).subtype
  have aux (n : ℕ) (x : P) (hx : x ^ (2 ^ n) = 1) (he : f x = 1) : x = 1 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', pow_mul] at hx
      have hs := ih _ hx (by rw [map_pow, he, one_pow])
      by_contra hn
      exact S.nontrivial_involution hk x (fun h => hn (Subtype.ext h))
        (congrArg (P : Subgroup H).subtype hs) he
  apply isCyclic_of_injective f
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  obtain ⟨n, hn⟩ := P.2 x
  exact aux n x hn hx

end PairSystem

end CayleyGame

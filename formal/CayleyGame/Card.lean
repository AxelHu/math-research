import CayleyGame.Polar
import CayleyGame.TwoGroup
import CayleyGame.Unique

/-!
# Restrictions on 2-subgroups

A mod-four lift forces the binary skew form to vanish on the
involutions. Without this lift the skew form leaves just the
elementary abelian group of order four as a noncyclic possibility.
-/

namespace CayleyGame

variable {G : Type*} [CommGroup G] [Finite G]

lemma two_distinct (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G) :
    ∃ x y : G, x^2 = 1 ∧ x ≠ 1 ∧ y^2 = 1 ∧ y ≠ 1 ∧ x ≠ y := by
  by_contra! h
  exact hn (cyclic_unique hp h)

theorem BinaryLaw.square_one (b : BinaryLaw G) (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G)
    (g : G) : g^2 = 1 := by
  obtain ⟨x, y, hx, nx, hy, ny, hxy⟩ := two_distinct hp hn
  obtain ⟨k, hk⟩ := hp g
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, pow_one] at hk
    rw [hk, one_pow]
  | succ k ih =>
    rw [pow_succ', pow_mul] at hk
    have hs := ih (g^2) hk
    by_contra he
    have ht (z : G) (hz : z^2 = 1) (nz : z ≠ 1) : g^2 = z := by
      by_contra hne
      have hd := b.polar hs he hz nz hne
      rw [pow_two, b.skew_mul, CharTwo.add_self_eq_zero] at hd
      exact zero_ne_one hd
    exact hxy ((ht x hx nx).symm.trans (ht y hy ny))

theorem BinaryLaw.card_four (b : BinaryLaw G) (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G) :
    Nat.card G = 4 := by
  obtain ⟨x, y, hx, nx, hy, ny, hxy⟩ := two_distinct hp hn
  have np : x*y ≠ 1 := by
    intro h
    apply hxy
    apply mul_left_cancel (a := x)
    rw [← pow_two, hx, h]
  let f : Fin 4 → G := fun i =>
    if i = 0 then 1 else if i = 1 then x else if i = 2 then y else x*y
  have hs : Function.Surjective f := by
    intro z
    by_cases hz : z = 1
    · exact ⟨0, hz.symm⟩
    by_cases hz' : x = z
    · exact ⟨1, hz'⟩
    by_cases hz'' : y = z
    · exact ⟨2, hz''⟩
    refine ⟨3, ?_⟩
    change x*y = z
    by_contra hnz
    have hq := b.square_one hp hn
    have ht := b.polar (hq _) np (hq _) hz hnz
    rw [b.skew_mul, b.polar hx nx (hq _) hz hz', b.polar hy ny (hq _) hz hz'',
      CharTwo.add_self_eq_zero] at ht
    exact zero_ne_one ht
  have hle : Nat.card G ≤ 4 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f hs
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  rw [hk] at hle ⊢
  have hlt : 2 ≤ k := by
    by_contra! h
    apply hn
    apply isCyclic_of_card_dvd_prime (p := 2)
    rw [hk]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp
  exact le_antisymm hle (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hlt)

end CayleyGame

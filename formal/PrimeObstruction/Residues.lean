import PrimeObstruction.Binary

/-! # Sharp prime-degree obstructions in the prime field -/

noncomputable section
namespace PrimeObstruction.Integral

open Sum

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {w : Signed (Symbol σ)} {k : ℤ}

section
variable {R : Type*} [CommRing R]

omit [Fintype σ] in
lemma even_swap (hk : Counts k w) {i j : σ} (h : i ≠ j) :
    pair R w (inl i) (inl j) + pair R w (inl j) (inl i) = (k : R)^2 := by
  have e := pair_swap w (show (inl i : Symbol σ) ≠ inl j by simpa)
  rw [hk, hk] at e
  have h' := congrArg (fun n : ℤ => (n : R)) e
  simpa only [Int.cast_add, pair_cast, Int.cast_mul, sign, Sum.elim_inl, Int.cast_one,
    mul_one, sq] using h'

lemma triangle (h : PassesFull R 2 w) (hk : Counts k w)
    {i j l : σ} (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    2 * (pair R w (inl i) (inl j) + pair R w (inl j) (inl l) +
      pair R w (inl l) (inl i)) = 3 * (k : R)^2 := by
  linear_combination
    edge h hij hij + edge h hjl hij + edge h hli hij -
    edge h hij.symm hij - edge h hjl.symm hij - edge h hli.symm hij +
    even_swap (R := R) hk hij + even_swap (R := R) hk hjl + even_swap (R := R) hk hli

end

theorem two_dvd (h : PassesFull (ZMod 2) 2 w) (hk : Counts k w)
    (hs : 2 < Fintype.card σ) : (2 : ℤ) ∣ k := by
  let e : Fin 3 ↪ σ := (Fin.castLEEmb hs).trans (Fintype.equivFin σ).symm.toEmbedding
  have h' := triangle h hk (i := e 0) (j := e 1) (l := e 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, show (3 : ZMod 2) = 1 by decide,
    one_mul] at h'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp (sq_eq_zero_iff.mp h'.symm)

theorem prime_dvd {p : ℕ} [hp : Fact p.Prime] (h : PassesFull (ZMod p) p w)
    (hk : Counts k w) (hs : p < Fintype.card σ) : (p : ℤ) ∣ k := by
  by_cases he : p = 2
  · subst p
    exact two_dvd h hk hs
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro e
    have eh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa)
    exact he (le_antisymm (Nat.le_of_dvd (by decide) eh) hp.out.two_le)
  have ho : OddCounts (k : ZMod p) w := by
    intro i
    have h' := score_map (Int.castRingHom (ZMod p)) w (basis ℤ (inr i))
    rw [hk.odd i, map_neg, basis_map] at h'
    exact h'.symm
  have hd (t : ℕ) (ht : p = t+1) : (p : ZMod p) ∣ (k : ZMod p) := by
    have ha : PassesFull (ZMod p) (t+1) w := by rwa [← ht]
    have he' := permutation_dvd h₂ ha ho (ht ▸ hs)
    rwa [← ht] at he'
  have he' := hd (p-1) (by have := hp.out.pos; omega)
  rw [ZMod.natCast_self, zero_dvd_iff] at he'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp he'

end PrimeObstruction.Integral

import PrimeObstruction.Alternating
import PrimeObstruction.FourPairs

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

variable {w : Signed Row} {k : ℤ}

def combine (w : Signed Row) (ps : List Factor) : ZMod 2 :=
  total w (ps.flatMap fun z => braid z.1 z.2)

lemma combine_add (a b : List Factor) :
    combine w (a ++ b) = combine w a + combine w b := by
  simp [combine, total]

lemma combine_cons (u v : Term) (ps : List Factor) :
    combine w ((u,v)::ps) = eval w u * eval w v + combine w ps := by
  unfold combine total
  rw [List.flatMap_cons, List.map_append, List.sum_append]
  exact congrArg (· + _) (braid_eval _ _ _)

lemma combine_factors (hk : Counts (2*k) w) (a b : Fin 4) :
    combine w (factors a b) = three w a b := by
  have he : combine w [] = 0 := rfl
  simp only [factors, combine_cons, he, single hk, zero_mul, add_zero]
  rfl

lemma combine_products (h : PassesFull (ZMod 2) 4 w) (hk : Counts (2*k) w) (a b : Fin 4) :
    combine w (products a b) = (k : ZMod 2)^2 := by
  rw [products, combine_cons, combine_add, combine_factors hk, combine_factors hk,
    doubled hk, doubled hk, three_zero h, add_zero, sq]

theorem four_dvd (h : PassesFull (ZMod 2) 4 w) (hk : Counts k w) : (4 : ℤ) ∣ k := by
  obtain ⟨m,he⟩ := two_dvd (to_two h) hk (by simp)
  rw [he] at hk ⊢
  have hz : total w (left ++ right) = 0 := zero_of_mask _ identity
  have hl := left_zero w h
  unfold total at hz hl
  rw [List.map_append, List.sum_append, hl, zero_add] at hz
  change combine w (products 1 2 ++ products 1 3 ++ products 2 3) = 0 at hz
  rw [combine_add, combine_add, combine_products h hk, combine_products h hk,
    combine_products h hk, CharTwo.add_self_eq_zero, zero_add] at hz
  have hm : (2 : ℤ) ∣ m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp (sq_eq_zero_iff.mp hz)
  omega

theorem four_iff (k : ℤ) :
    (∃ l : List Row, Even l.length ∧ Counts k (signed true l) ∧
      PassesFull ℤ 4 (signed true l)) ↔ (12 : ℤ) ∣ k := by
  constructor
  · rintro ⟨l,_,hk,h⟩
    have he : PassesFull (ZMod 2) 4 (signed true l) :=
      fun π => (h π).map (Int.castRingHom (ZMod 2))
    have h₄ := four_dvd he hk
    have h₃ : (3 : ℤ) ∣ k := integral_permutation_dvd (t := 2)
      (fun π L hn hl => h π L hn (by omega)) hk.odd (by simp)
    omega
  · intro h
    have hm : multiplier 4 ∣ 12 :=
      multiplier_dvd (by intro i hi he; interval_cases i <;> decide)
    have he : (multiplier 4 : ℤ) ∣ k :=
      dvd_trans (by exact_mod_cast hm : (multiplier 4 : ℤ) ∣ 12) h
    exact alternating_full_upper (by decide) he

end PrimeObstruction.Integral.Four

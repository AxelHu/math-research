import PrimeObstruction.FourExpansion

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

variable {w : Signed Row} {k : ℤ}

lemma to_two (h : PassesFull (ZMod 2) 4 w) : PassesFull (ZMod 2) 2 w :=
  fun π L hn hl => h π L hn (by omega)

lemma single (hk : Counts (2*k) w) (x : Row) : (eval w [x] : ZMod 2) = 0 := by
  have h := score_map (Int.castRingHom (ZMod 2)) w (basis ℤ x)
  rw [hk, basis_map] at h
  have he : coefficient [basis (ZMod 2) x] w = score w (basis (ZMod 2) x) := by
    have hv := congrArg (Int.castRingHom (ZMod 2)) (score_linear w (basis ℤ x))
    rw [score_map, map_coefficient] at hv
    simpa only [List.map_cons, List.map_nil, basis_map] using hv
  rw [show (eval w [x] : ZMod 2) = _ from he, ← h]
  simp [show (2 : ZMod 2) = 0 by decide]

lemma doubled (hk : Counts (2*k) w) (a : Fin 4) :
    (eval w [inr a,inr a] : ZMod 2) = (k : ZMod 2) := by
  let f : Row → ℤ := basis ℤ (inr a)
  have h := PrimeObstruction.Series.Word.series_mult w [f] [f]
  have eq : f * f = f := by unfold f; rw [basis_mul, if_pos rfl]
  simp only [PrimeObstruction.Series.quasi, PrimeObstruction.Series.Word.series,
    eq, score_linear] at h
  rw [show score w f = -(2*k) by exact hk.odd a] at h
  have e : pair ℤ w (inr a) (inr a) = 2*k^2+k := by
    change coefficient [f,f] w = _
    linarith only [h]
  change pair (ZMod 2) w (inr a) (inr a) = _
  rw [← pair_cast, e]
  simp [show (2 : ZMod 2) = 0 by decide]

def cross (w : Signed Row) (i a : Fin 4) : ZMod 2 :=
  eval w [inl i, inr a]

lemma shift (h : PassesFull (ZMod 2) 4 w) (i a b : Fin 4) (hi : i ≠ 0) :
    cross w i b = cross w i a + (cross w 1 b - cross w 1 a) := by
  obtain ⟨x,hx⟩ := exists_ne a
  obtain ⟨y,hy⟩ := exists_ne b
  change pair (ZMod 2) w (inl i) (inr b) =
    pair (ZMod 2) w (inl i) (inr a) +
    (pair (ZMod 2) w (inl 1) (inr b) - pair (ZMod 2) w (inl 1) (inr a))
  have ho : (1 : Fin 4) ≠ 0 := by decide
  linear_combination
    edge (to_two h) hi hy - edge (to_two h) ho hy -
    edge (to_two h) hi hx + edge (to_two h) ho hx

def three (w : Signed Row) (a b : Fin 4) : ZMod 2 :=
  cross w 1 a * cross w 2 b + (cross w 1 a * cross w 3 b +
    cross w 2 a * cross w 3 b)

lemma three_zero (h : PassesFull (ZMod 2) 4 w) (a b : Fin 4) :
    three w a b + three w b a = 0 := by
  unfold three
  rw [shift h 2 a b (by decide), shift h 3 a b (by decide)]
  have e : (2 : ZMod 2) = 0 := by decide
  ring_nf
  simp [e]

end PrimeObstruction.Integral.Four

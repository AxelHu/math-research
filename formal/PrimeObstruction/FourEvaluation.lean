import PrimeObstruction.FourIdentity

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

open PrimeObstruction.Series (quasi)
open PrimeObstruction.Series.Word (delta delta_nil delta_cons series_mult quasi_zero)

variable {R : Type*} [CommRing R] (w : Signed Row)

def eval (w : Signed Row) (u : Term) : R := coefficient (u.map (basis R)) w

lemma sum_push (F : Term → R) (x : Row) (A : Terms) :
    ((push x A).map F).sum = (A.map fun l => F (x::l)).sum := by
  simp only [push, List.map_map, Function.comp_def]

lemma zero_slot (A B : List (Row → ℤ)) :
    coefficient (A ++ (0 : Row → ℤ)::B) w = 0 := by
  have e := coefficient_split (id : Row → Row) w A (0 : Row → ℤ) B
  simpa [pull, Function.comp_id] using e

lemma basis_mul (x y : Row) :
    basis ℤ x * basis ℤ y = if x = y then basis ℤ x else 0 := by
  funext z
  by_cases h : x = y
  · subst y
    by_cases e : z = x <;> simp [basis,e]
  · by_cases e : z = x <;> simp [basis,e,h]

lemma braid_value (u v : Term) (A : List (Row → ℤ)) :
    ((braid u v).map fun l => coefficient (A ++ delta l) w).sum =
      quasi (fun l => coefficient (A ++ l) w) (delta u) (delta v) := by
  induction u generalizing v A with
  | nil => simp only [braid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, PrimeObstruction.Series.Word.delta_nil, quasi]
  | cons x u ih =>
    induction v generalizing A with
    | nil =>
      rw [show braid (x::u) [] = [x::u] from rfl, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero,
        PrimeObstruction.Series.Word.delta_cons, PrimeObstruction.Series.Word.delta_nil, quasi]
    | cons y v hv =>
      have ep (z : Row) (l : Terms) :
          ((push z l).map fun s => coefficient (A ++ delta s) w).sum =
          (l.map fun s => coefficient (A ++ [basis ℤ z] ++ delta s) w).sum := by
        rw [sum_push]
        simp only [delta_cons, List.append_assoc, List.singleton_append]
      rw [braid_step, List.map_append, List.sum_append, List.map_append, List.sum_append,
        ep, ep, ih, hv]
      by_cases hxy : x = y
      · subst y
        rw [if_pos rfl, ep, ih]
        simp only [delta_cons, List.append_assoc, List.singleton_append]
        rw [quasi.eq_3 (fun l => coefficient (A ++ l) w), basis_mul, if_pos rfl]
      · rw [if_neg hxy, List.map_nil, List.sum_nil]
        simp only [delta_cons, List.append_assoc, List.singleton_append]
        rw [quasi.eq_3 (fun l => coefficient (A ++ l) w), basis_mul, if_neg hxy]
        simp only [zero_slot, quasi_zero]

theorem braid_int (u v : Term) :
    ((braid u v).map (eval w : Term → ℤ)).sum = eval w u * eval w v :=
  (braid_value w u v []).trans (series_mult w (delta u) (delta v))

theorem braid_eval (u v : Term) :
    ((braid u v).map (eval w : Term → ZMod 2)).sum = eval w u * eval w v := by
  have he (z : Term) : (Int.castRingHom (ZMod 2)) (eval w z) = eval w z := by
    unfold eval
    rw [map_coefficient, List.map_map]
    congr 1
    exact List.map_congr_left (fun x _ => basis_map (Int.castRingHom (ZMod 2)) x)
  have h := congrArg (Int.castRingHom (ZMod 2)) (braid_int w u v)
  simpa only [map_list_sum, List.map_map, Function.comp_def, he, map_mul] using h

end PrimeObstruction.Integral.Four

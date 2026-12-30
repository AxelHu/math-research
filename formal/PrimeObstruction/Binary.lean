import PrimeObstruction.Universal

/-!
# The second-order test in characteristic two

Compare the two orientations of a triangle in the first family,
keeping the target ordered pair fixed. All terms involving the
second family occur with the same multiplicity on both sides.
-/

noncomputable section
namespace PrimeObstruction.Integral
open Finset Sum

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {w : Signed (Symbol σ)}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

lemma lin (s t : List (ι → R)) (w : Signed ι) (u v : ι → R) :
    coefficient (s ++ (u+v)::t) w =
      coefficient (s ++ u::t) w + coefficient (s ++ v::t) w := by
  have e (f : ι → R) : coefficient (s ++ f::t) w =
      ∑ i, f i * coefficient (s ++ basis R i::t) w := by
    simpa [pull, Function.comp_id] using coefficient_split (id : ι → ι) w s f t
  rw [e, e u, e v]
  simp only [Pi.add_apply, add_mul, sum_add_distrib]

omit [Fintype ι] in
def pair (R : Type*) [CommRing R] (w : Signed ι) (i j : ι) : R :=
  coefficient [basis R i, basis R j] w

omit [Fintype ι] in
lemma pair_swap (w : Signed ι) {i j : ι} (hij : i ≠ j) :
    pair ℤ w i j + pair ℤ w j i = score w (basis ℤ i) * score w (basis ℤ j) := by
  have h := PrimeObstruction.Series.Word.series_mult w [basis ℤ i] [basis ℤ j]
  have hz : basis ℤ i * basis ℤ j = (0 : ι → ℤ) := by
    funext x
    by_cases hx : x = i <;> simp [basis,hx,hij]
  have he : score w (0 : ι → ℤ) = 0 := by simp [score]
  simp only [PrimeObstruction.Series.quasi, PrimeObstruction.Series.Word.series, hz,
    score_linear, he, add_zero] at h
  exact h

omit [Fintype ι] in
lemma pair_cast (w : Signed ι) (i j : ι) :
    (pair ℤ w i j : R) = pair R w i j := by
  change Int.castRingHom R (coefficient [_,_] w) = _
  rw [map_coefficient]
  simp only [List.map_cons, List.map_nil, basis_map, pair]

end

omit [Fintype σ] in
lemma match_two {i j u v : σ} (hij : i ≠ j) (huv : u ≠ v) :
    ∃ π : Equiv.Perm σ, π i = u ∧ π j = v := by
  let e := Equiv.swap i u
  have hi : e i = u := Equiv.swap_apply_left _ _
  have h : e j ≠ u := fun he => hij (e.injective (hi.trans he.symm))
  refine ⟨e.trans (Equiv.swap (e j) v), ?_, ?_⟩
  · rw [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne h.symm huv]
  · exact Equiv.swap_apply_left _ _

variable {R : Type*} [CommRing R]

lemma edge (h : PassesFull R 2 w) {i j u v : σ} (hij : i ≠ j) (huv : u ≠ v) :
    pair R w (inl i) (inl j) + pair R w (inl i) (inr v) +
    (pair R w (inr u) (inl j) + pair R w (inr u) (inr v)) = 0 := by
  obtain ⟨π,hπ,hπ'⟩ := match_two hij huv
  have e (x : σ) : basis R (π x) ∘ permutation π =
      basis R (inl x) + basis R (inr (π x)) := by
    funext z
    cases z <;> simp [basis, permutation]
  have hm := (h π).passes [basis R (π i), basis R (π j)] (by simp) (by simp)
  simp only [pull, List.map_cons, List.map_nil, e] at hm
  rw [hπ, hπ'] at hm
  have le (a b c : Symbol σ → R) : coefficient [a+b,c] w =
      coefficient [a,c] w + coefficient [b,c] w := lin [] [c] w a b
  have ri (a b c : Symbol σ → R) : coefficient [a,b+c] w =
      coefficient [a,b] w + coefficient [a,c] w := lin [a] [] w b c
  rw [le, ri, ri] at hm
  exact hm

end PrimeObstruction.Integral

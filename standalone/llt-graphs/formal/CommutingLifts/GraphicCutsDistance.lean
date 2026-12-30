module
public import CommutingLifts.GraphicCutsComparison

/-!
# Recovering every tree distance from its product under formal translation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

variable {E : Type*} [DecidableEq E] {K : Type*} [CommRing K] [IsDomain K]

theorem first_ne (n : ℕ) (u : Orders n) (f : Form n K) (h : First n u f) : f ≠ 0 := by
  induction n with
  | zero =>
    change f = 1 at h
    rw [h]
    exact one_ne_zero
  | succ n ih =>
    obtain ⟨g,rfl,hg⟩ := h
    apply mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
    intro he
    exact ih _ _ hg (by rw [he,map_zero])

theorem charge_eq (K : Type*) [CommRing K] [IsDomain K]
    (n : ℕ) (P : Labels n → Finset E) (i j : Labels n) (e : E) :
    deg (directions K n i - directions K n j) (linear n (flag K P e)) = charge P i j e := by
  by_cases h : flag K P e i = flag K P e j
  · have hc : charge P i j e = 0 := by
      by_cases a : e ∈ P i <;> by_cases b : e ∈ P j <;> simp [charge, flag, a, b] at h ⊢
    exact le_antisymm (charge_bound n P i j e) (hc ▸ Nat.zero_le _)
  have hc : charge P i j e = 1 := by
    by_cases a : e ∈ P i <;> by_cases b : e ∈ P j <;> simp [charge, flag, a, b] at h ⊢
  have hn : (MvPolynomial.C (flag K P e i - flag K P e j) : Form n K) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr h)
  rw [deg, along, hc, Polynomial.natDegree_add_eq_right_of_natDegree_lt,
    Polynomial.natDegree_C_mul_X _ hn]
  rw [Polynomial.natDegree_C_mul_X _ hn, Polynomial.natDegree_C]
  exact Nat.zero_lt_one

attribute [local instance] labels

theorem product_distance (K : Type*) [CommRing K] [IsDomain K]
    (n : ℕ) {B : Square (Labels n)} {P : Labels n → Finset E} (h : Paths B P)
    (ht : Tree B) (hb : B (base n) (base n) = 0) (i j : Labels n) :
    deg (directions K n i - directions K n j) (product K n P) = distance B i j := by
  obtain ⟨u,hu⟩ := GraphicCuts.read n B ht hb
  have ne := first_ne n u _ (product_first K _ _ _ _ h hu)
  unfold product at ne
  rw [deg, product, map_prod, Polynomial.natDegree_prod, ← charge_sum h]
  · exact sum_congr rfl fun e _ => charge_eq K n P i j e
  · exact fun e he => move_ne _ (prod_ne_zero_iff.mp ne e he)

theorem recover {n : ℕ} {L M B : Square (Labels n)} (hs : Sym L) (hm : Sym M)
    (inc : ∀ i j, M i j ≤ L i j) (he : ∀ u, Accepted n L u → Accepted n M u)
    (ht : Tree B) (hb : B (base n) (base n) = 0) (hf : Fits B L) : Fits B M := by
  have hle : space ℤ n M ≤ space ℤ n L :=
    fun _ h i j => (h i j).trans (inc i j)
  have hW : space ℤ n L ≤ space ℤ n M := by
    apply spanning n L hs _ hle
    intro u hu
    have hp := poly_spec ℤ hm ⟨u,he u hu⟩
    exact ⟨_,hp.1,hp.2⟩
  intro i j
  rw [← product_distance ℤ n ht.paths ht hb]
  exact hW (product_edges ℤ n ht.paths hf) i j

end Shift

end GraphicCuts

end
end CommutingLifts

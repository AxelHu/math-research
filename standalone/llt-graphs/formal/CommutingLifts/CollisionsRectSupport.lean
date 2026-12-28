module
public import CommutingLifts.CollisionsRectCharacter

/-!
# Monomial support of a rectangle in any alphabet, including the vanishing range
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


variable {m : ℕ}

/-- Each variable is used at most once per column. This is proved on
the transfer matrices themselves, including a nonconsecutive alphabet. -/
theorem walk_support {v : Shape b c} {f : Fin n → Fin m} (hf : Function.Injective f)
    (a : Fin m →₀ ℕ) (h : (walk b c (X (R := ℤ) ∘ f) 0 v).coeff a ≠ 0) (i : Fin m) :
    a i ≤ c ∧ (i ∉ Set.range f → a i = 0) := by
  induction n generalizing v a with
  | zero =>
    rw [no_steps,Matrix.one_apply] at h
    split at h
    · rw [MvPolynomial.coeff_one] at h
      have ha : a = 0 := Classical.byContradiction fun he => h (ite_eq_right he)
      simp [ha]
    · exact (h (by simp)).elim
  | succ n ih =>
    rw [restrict_walk,MvPolynomial.coeff_sum] at h
    obtain ⟨u,hu,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have hb := (mem_filter.mp hu).2.2.bound
    let l := f (Fin.last n)
    let p : Fin m →₀ ℕ := Finsupp.single l (area v - area u)
    let g := f ∘ Fin.castSucc
    change (walk b c (X (R := ℤ) ∘ g) 0 u * X l ^ (area v - area u)).coeff a ≠ 0 at hn
    rw [X_pow_eq_monomial,coeff_mul_monomial'] at hn
    have hp : p ≤ a := Classical.byContradiction fun he => hn (ite_eq_right he)
    rw [ite_eq_left hp,mul_one] at hn
    obtain ⟨hx,hy⟩ := ih (v := u) (hf.comp (Fin.castSucc_injective _)) (a-p) hn
    have he : (a-p) i + p i = a i := DFunLike.congr_fun (tsub_add_cancel_of_le hp) i
    by_cases hi : i = l
    · have ho : i ∉ Set.range g := by
        rintro ⟨j,hj⟩
        exact Fin.castSucc_ne_last j (hf (hj.trans hi))
      have h0 := hy ho
      have hw : p i = area v - area u := by rw [hi]; exact Finsupp.single_eq_same
      exact ⟨by omega,fun h => (h ⟨_,hi.symm⟩).elim⟩
    · have hw : p i = 0 := Finsupp.single_eq_of_ne hi
      have ht : a i = (a-p) i := by omega
      rw [ht]
      exact ⟨hx,fun hm => hy (fun ⟨j,hj⟩ => hm ⟨j.castSucc,hj⟩)⟩

def poly (b c n : ℕ) := walk b c (X (R := ℤ) (σ := Fin n)) 0 (full b c)

theorem poly_bound (a : Fin n →₀ ℕ) (h : (poly b c n).coeff a ≠ 0) (i : Fin n) :
    a i ≤ c :=
  (walk_support (f := id) (v := full b c) Function.injective_id a h i).1

theorem poly_eq (h : b ≤ n) : poly b c n = schurPoly ℤ (rectangle b c n) := by
  rw [poly,full_value _ h,universal]

theorem poly_zero (h : n < b) : poly b c n = 0 ∨ c = 0 := by
  by_cases hc : c = 0
  · exact Or.inr hc
  left
  by_contra hp
  have he := (walk_valid _ hp).2 n le_rfl
  have eq : width (full b c) n = c := dite_eq_left h
  exact hc (eq.symm.trans he)

end Rect

end Collisions

end
end CommutingLifts

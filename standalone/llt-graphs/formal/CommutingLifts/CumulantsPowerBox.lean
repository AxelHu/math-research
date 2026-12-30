module
public import CommutingLifts.CumulantsDualPath

/-!
# Regular sequences of powers in coefficient coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Coordinate.PowerBox
open Cochains MvPolynomial Finset
open scoped Classical

variable {K : Type*} [CommRing K] {s k i : ℕ} (N : ℕ)

abbrev Index (s : ℕ) := Fin s →₀ ℕ

theorem assemble (w : Index s → K) (S : Finset (Index s))
    (h : ∀ n, w n ≠ 0 → n ∈ S) :
    ∃ p : Pol K s, ∀ n, p.coeff n = w n := by
  refine ⟨∑ n ∈ S, monomial n (w n), fun n => ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial,sum_ite_eq]
  split
  · rfl
  · rename_i hn
    exact (not_ne_iff.mp (mt (h n) hn)).symm

theorem strip (e : Index s) (p : Pol K s) :
    ∃ q : Pol K s, ∀ n, q.coeff n = p.coeff (e+n) := by
  refine assemble _ (p.support.image (· - e)) ?_
  intro n hn
  exact mem_image.mpr ⟨e+n,mem_support_iff.mpr hn,add_tsub_cancel_left _ _⟩

/-- Only the first k exponents are bounded. -/
def Low (k : ℕ) (n : Index s) := ∀ j : Fin s, j.val < k → n j ≤ N

def zone (K : Type*) [CommRing K] (s k : ℕ) : Ideal (Pol K s) where
  carrier := {p | ∀ n, Low N k n → p.coeff n = 0}
  zero_mem' _ _ := rfl
  add_mem' {p q} hp hq n hn := by rw [AddMonoidAlgebra.coeff_add,_root_.add_apply,hp n hn,hq n hn,add_zero]
  smul_mem' r p hp n hn := by
    rw [smul_eq_mul,coeff_mul]
    apply sum_eq_zero
    intro a ha
    have he := mem_antidiagonal.mp ha
    have hb : a.2 ≤ n := by rw [← he]; exact le_add_self
    rw [hp a.2 (fun j hj => (hb j).trans (hn j hj)),mul_zero]

theorem step (j : Fin s) (p : Pol K s) :
    p ∈ zone N K s (j.val+1) ↔
      ∃ q, p - X j ^ (N+1) * q ∈ zone N K s j.val := by
  constructor
  · intro hp
    let e := Finsupp.single j (N+1)
    obtain ⟨q,hq⟩ := strip e p
    refine ⟨q,fun n hn => ?_⟩
    rw [AddMonoidAlgebra.coeff_sub,_root_.sub_apply,X_pow_eq_monomial,coeff_monomial_mul']
    by_cases h : e ≤ n
    · rw [ite_eq_left h,one_mul,hq,add_tsub_cancel_of_le h,sub_self]
    · rw [ite_eq_right h,sub_zero]
      apply hp n
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with he|he
      · exact hn l he
      · rw [Fin.ext he]
        exact Nat.le_of_not_gt fun hh => h (Finsupp.single_le_iff.mpr hh)
  · rintro ⟨q,hq⟩ n hn
    have he := hq n (fun l hl => hn l (by omega))
    rw [AddMonoidAlgebra.coeff_sub,_root_.sub_apply,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right
      (fun h => Nat.not_succ_le_self _ ((Finsupp.single_le_iff.mp h).trans
        (hn j (by omega)))),sub_zero] at he
    exact he

theorem cancel (j : Fin s) (p : Pol K s) (h : X j ^ (N+1) * p ∈ zone N K s j.val) :
    p ∈ zone N K s j.val := by
  intro n hn
  have he := h (Finsupp.single j (N+1) + n) (fun l hl => by
    have hne : j ≠ l := fun e => (lt_irrefl _ (e ▸ hl))
    rw [_root_.add_apply,Finsupp.single_eq_of_ne hne.symm,zero_add]
    exact hn l hl)
  rwa [X_pow_eq_monomial,coeff_monomial_mul,one_mul] at he

def powers (K : Type*) [CommRing K] (s : ℕ) : Parameters (Pol K s) s where
  x k := (coords K s k)^(N+1)
  J := zone N K s
  base := by
    apply bot_unique
    intro p hp
    apply Ideal.mem_bot.mpr
    ext n
    exact hp n (fun l h => by omega)
  step k hk p := by simpa only [coords,dite_eq_left hk] using step N ⟨k,hk⟩ p
  cancel k hk p := by simpa only [coords,dite_eq_left hk] using cancel N ⟨k,hk⟩ p

end Coordinate.PowerBox

end Cumulants

end
end CommutingLifts

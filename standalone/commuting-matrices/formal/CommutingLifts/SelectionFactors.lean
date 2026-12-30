module
public import CommutingLifts.SelectionEnergy
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The leading monomial forced by a collection of two-point restrictions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

abbrev YExp (n : ℕ) := Fin n →₀ ℕ
abbrev YPoly (n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (Fin n) R
abbrev lexY (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.lex

def unitMon (i : Fin n) : YExp n := Finsupp.single i 1

def topMon (p : Fin n × Fin n) : YExp n :=
  if (lexY n).toSyn (unitMon p.1) < (lexY n).toSyn (unitMon p.2)
  then unitMon p.2 else unitMon p.1

def hits (x : Powers n) (w : Word n l) :=
  (univ : Finset (Fin n × Fin n)).filter fun p => edge x w p.1 p.2

def root (x : Powers n) (w : Word n l) : YExp n := ∑ p ∈ hits x w, topMon p

theorem hit_count (x : Powers n) (w : Word n l) : (hits x w).card = score x w := by
  calc
    _ = ∑ p : Fin n × Fin n, if edge x w p.1 p.2 then 1 else 0 := by simp [hits]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem root_degree (x : Powers n) (w : Word n l) : Finsupp.degree (root x w) = score x w := by
  have h (p : Fin n × Fin n) : Finsupp.degree (topMon p) = 1 := by
    unfold topMon
    split <;> simp [unitMon]
  rw [root, map_sum]
  simp [h, hit_count]

def fuse (i j : Fin n) (k : Fin n) := if k = i then j else k

theorem fuse_swap (i j k : Fin n) : fuse i j (Equiv.swap i j k) = fuse i j k := by
  by_cases hi : k = i
  · subst k; simp [fuse]
  by_cases hj : k = j
  · subst k; simp [fuse]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem distinct_fusion {x : Powers n} {w : Word n l} {p q : Fin n × Fin n}
    (hp : p ∈ hits x w) (hq : q ∈ hits x w) (hne : p ≠ q) :
    fuse p.1 p.2 q.1 ≠ fuse p.1 p.2 q.2 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,m⟩ := q
  have hij : height x i < height x j := (mem_filter.mp hp).2.1
  have hkm : height x k < height x m := (mem_filter.mp hq).2.1
  have hkj : k = j → m = i → False := by rintro rfl rfl; omega
  have hki : k = i → m = j → False := by rintro rfl rfl; exact hne rfl
  have h : k ≠ m := by rintro rfl; omega
  dsimp only [fuse]
  split_ifs <;> grind

variable {R : Type*} [CommRing R]

theorem fuse_dvd (P : YPoly n R) (i j : Fin n) :
    (X i - X j) ∣ P - rename (fuse i j) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P k hp =>
    have h : (X i - X j : YPoly n R) ∣ X k - X (fuse i j k) := by
      by_cases hki : k = i
      · subst k; simp [fuse]
      · simp [fuse, hki]
    rw [map_mul, rename_X, show P * X k - rename (fuse i j) P * X (fuse i j k) =
        (P - rename (fuse i j) P) * X k + rename (fuse i j) P * (X k - X (fuse i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

theorem top_difference [Nontrivial R] {i j : Fin n} (h : i ≠ j) :
    (lexY n).degree (X i - X j : YPoly n R) = topMon (i, j) := by
  have hne : (lexY n).toSyn (unitMon i) ≠ (lexY n).toSyn (unitMon j) := by
    exact fun he => h (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
      ((lexY n).toSyn.injective he))
  dsimp only [topMon]
  split
  next hlt =>
    rw [← neg_sub (X j) (X i), MonomialOrder.degree_neg,
      MonomialOrder.degree_sub_of_lt, MonomialOrder.degree_X]
    · rfl
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
    exact hlt
  next hnlt =>
    rw [MonomialOrder.degree_sub_of_lt, MonomialOrder.degree_X]
    · rfl
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
    exact lt_of_le_of_ne (not_lt.mp hnlt) hne.symm

/-- For every scored pair the coefficient vanishes under the corresponding
identification. Factor one linear form at a time, preserving vanishing on
all the remaining pairs. -/
theorem forced_monomial {R : Type*} [CommRing R] [IsDomain R]
    {x : Powers n} {w : Word n l} (s : Finset (Fin n × Fin n)) (hs : s ⊆ hits x w)
    (P : YPoly n R) (hp : P ≠ 0)
    (h : ∀ p ∈ s, rename (fuse p.1 p.2) P = 0) :
    ∃ m : YExp n, (lexY n).degree P = (∑ p ∈ s, topMon p) + m := by
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨_, by rw [sum_empty, zero_add]⟩
  | insert p s hps ih =>
    have hp1 := hs (mem_insert_self p s)
    have hs1 : s ⊆ hits x w := fun _ h => hs (mem_insert_of_mem h)
    have hne : p.1 ≠ p.2 := by
      intro he
      have hh := (mem_filter.mp hp1).2.1
      rw [he] at hh
      exact (lt_irrefl _ hh)
    have hd := fuse_dvd P p.1 p.2
    rw [h p (mem_insert_self ..), sub_zero] at hd
    obtain ⟨Q, he⟩ := hd
    have hq : Q ≠ 0 := by rintro rfl; simp [he] at hp
    have hz (q : Fin n × Fin n) (hq : q ∈ s) : rename (fuse q.1 q.2) Q = 0 := by
      have hu := h q (mem_insert_of_mem hq)
      rw [he, map_mul, map_sub, rename_X, rename_X] at hu
      exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr
        (X_injective.ne (distinct_fusion (hs1 hq) hp1 (by rintro rfl; contradiction))))
    obtain ⟨m, hm⟩ := ih hs1 Q hq hz
    refine ⟨m, ?_⟩
    rw [he, MonomialOrder.degree_mul (sub_ne_zero.mpr (X_injective.ne hne)) hq,
      top_difference hne, hm, sum_insert hps, add_assoc]

end Plane

end
end CommutingLifts

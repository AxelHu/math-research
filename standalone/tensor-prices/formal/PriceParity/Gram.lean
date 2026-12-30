module
public import PriceParity.Recover

@[expose] public section

/-!
# Strict positivity for sums of subgroup averages

This finite Gram calculation works over the integers in any abelian
group, including an infinite group of phases. The signed distribution
has finite support. No Fourier or torsion argument is needed.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {G D R P : Type*} [AddCommGroup G] [Fintype D] [Fintype R]
    [AddCommGroup R] [Fintype P] [DecidableEq G]

def mass (u : D → G) (w : D → ℤ) (x : G) : ℤ :=
  ∑ i, if u i = x then w i else 0

def average (f : R →+ G) (m : G → ℤ) (x : G) : ℤ :=
  ∑ r, m (x + f r)

omit [AddCommGroup G] in
lemma mass_test (u : D → G) (w : D → ℤ) (s : Finset G) (hs : ∀ i, u i ∈ s)
    (k : G → ℤ) :
    ∑ x ∈ s, mass u w x * k x = ∑ i, w i * k (u i) := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ =>
    (sum_ite_eq s (u i) (fun x => w i * k x)).trans (ite_eq_left (hs i))

omit [AddCommGroup G] in
lemma mass_zero (u : D → G) (w : D → ℤ) (h : ∀ x, mass u w x = 0) (k : G → ℤ) :
    ∑ i, w i * k (u i) = 0 := by
  let s := univ.image u
  rw [← mass_test u w s (fun i => mem_image_of_mem _ (mem_univ i))]
  simp [h]

omit [DecidableEq G] in
lemma average_translate (f : R →+ G) (m : G → ℤ) (x : G) (t : R) :
    average f m (x - f t) = average f m x := by
  apply Fintype.sum_equiv (Equiv.subRight t)
  intro r
  change m (x - f t + f r) = m (x + f (r-t))
  rw [map_sub,sub_add_eq_add_sub,add_sub_assoc]

lemma average_square (f : R →+ G) (u : D → G) (w : D → ℤ) (s : Finset G)
    (hs : ∀ i r, u i - f r ∈ s) :
    (∑ x ∈ s, average f (mass u w) x ^ 2) =
      (Fintype.card R : ℤ) * ∑ i, w i * average f (mass u w) (u i) := by
  let k := average f (mass u w)
  have hh (x : G) : k x = ∑ r, mass (fun i => u i - f r) w x := by
    simp only [k,average,mass,sub_eq_iff_eq_add]
  calc
    _ = ∑ x ∈ s, (∑ r, mass (fun i => u i - f r) w x) * k x := by
      apply sum_congr rfl
      intro x _
      rw [← hh,sq]
    _ = ∑ _ : R, ∑ i, w i * k (u i) := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [mass_test _ w s (fun i => hs i r)]
      exact sum_congr rfl fun i _ => congrArg (w i * ·) (average_translate f _ _ _)
    _ = _ := by rw [sum_const,card_univ,Int.nsmul_eq_mul]

lemma average_form_nonneg (f : R →+ G) (u : D → G) (w : D → ℤ) :
    0 ≤ ∑ i, w i * average f (mass u w) (u i) := by
  have hp : (0 : ℤ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  let s := univ.image (fun d : D × R => u d.1 - f d.2)
  rw [← mul_nonneg_iff_of_pos_left hp,← average_square f u w s
    (fun i r => mem_image_of_mem _ (mem_univ (i,r)))]
  exact sum_nonneg fun _ _ => sq_nonneg _


theorem average_injective (f : P → R →+ G) (h₀ : ∃ p, f p = 0)
    (u : D → G) (w : D → ℤ)
    (h : ∀ k : G → ℤ, (∑ i, w i * ∑ p, average (f p) k (u i)) = 0) :
    ∀ k : G → ℤ, (∑ i, w i * k (u i)) = 0 := by
  have hh := h (mass u w)
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  obtain ⟨p,hp⟩ := h₀
  have he := (sum_eq_zero_iff_of_nonneg
    (fun j _ => average_form_nonneg (f j) u w)).mp hh p (mem_univ p)
  rw [hp] at he
  apply mass_zero
  intro x
  let s := insert x (univ.image u)
  have hs (i : D) (r : R) : u i - (0 : R →+ G) r ∈ s := by
    rw [AddMonoidHom.zero_apply,sub_zero]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have ht := average_square (0 : R →+ G) u w s hs
  rw [he,mul_zero] at ht
  have hz := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun y _ => sq_nonneg (average (0 : R →+ G) (mass u w) y))).mp ht x (mem_insert_self ..))
  have hc : (Fintype.card R : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [average,Int.nsmul_eq_mul,hc] using hz


end
end PhasePrices.Parity

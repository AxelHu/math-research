import CutOverlaps.LagSparse

/-! Independent uniform starts. Coordinate permutations
give the exact two-coordinate marginal without imposing
a nonemptiness condition on the set of test blocks. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags.Draws

abbrev Space (n m : ℕ) := Fin (2*m) → Fin n

variable {n m : ℕ}

def prob (n m : ℕ) (_ : Space n m) := 1 / (Fintype.card (Space n m) : ℝ)

theorem total (pos : 0 < n) (m : ℕ) : ∑ u, prob n m u = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have large : 0 < (Fintype.card (Space n m):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (∑ u, prob n m u) = ∑ _ : Space n m,
    1 / (Fintype.card (Space n m) : ℝ) by rfl,sum_const,card_univ,nsmul_eq_mul]
  field_simp

def restrictTwo (i j : Fin (2*m)) (u : Space n m) := (u i,u j)

def switch (i j : Fin (2*m)) (a b : Fin n × Fin n) : Equiv.Perm (Space n m) :=
  Equiv.piCongrRight fun t =>
    if t = i then Equiv.swap a.1 b.1 else if t = j then Equiv.swap a.2 b.2 else Equiv.refl _

theorem changed {i j : Fin (2*m)} (ne : i ≠ j) (a b : Fin n × Fin n) (u : Space n m) :
    restrictTwo i j (switch i j a b u) = b ↔ restrictTwo i j u = a := by
  have one : Equiv.swap a.1 b.1 (u i) = b.1 ↔ u i = a.1 := by
    simpa only [Equiv.swap_apply_left] using
      (show Equiv.swap a.1 b.1 (u i) = Equiv.swap a.1 b.1 a.1 ↔ u i = a.1 from
        (Equiv.swap a.1 b.1).injective.eq_iff)
  have two : Equiv.swap a.2 b.2 (u j) = b.2 ↔ u j = a.2 := by
    simpa only [Equiv.swap_apply_left] using
      (show Equiv.swap a.2 b.2 (u j) = Equiv.swap a.2 b.2 a.2 ↔ u j = a.2 from
        (Equiv.swap a.2 b.2).injective.eq_iff)
  rw [Prod.ext_iff,Prod.ext_iff]
  simp [restrictTwo,switch,ne.symm,one,two]

def pairMass (i j : Fin (2*m)) (a : Fin n × Fin n) :=
  ∑ u, if restrictTwo i j u = a then prob n m u else 0

theorem equal {i j : Fin (2*m)} (ne : i ≠ j) (a b : Fin n × Fin n) :
    pairMass i j a = pairMass i j b := by
  refine Fintype.sum_equiv (switch i j a b) _ _ ?_
  intro u
  simp only [changed ne,prob]

theorem marginal {i j : Fin (2*m)} (ne : i ≠ j) (a : Fin n × Fin n) (pos : 0 < n) :
    pairMass i j a = 1 / ((n:ℝ)*n) := by
  have all : ∑ b : Fin n × Fin n, pairMass i j b = 1 := by
    unfold pairMass
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true]
    exact total pos m
  have same (b : Fin n × Fin n) := equal ne b a
  have fixed : (∑ b : Fin n × Fin n, pairMass i j b) = ∑ _ : Fin n × Fin n, pairMass i j a :=
    sum_congr rfl fun b _ => same b
  rw [fixed] at all
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_comm _ (pairMass i j a)] at all
  exact (eq_div_iff (by positivity : (n:ℝ)*n ≠ 0)).mpr all

end CutOverlaps.Lags.Draws

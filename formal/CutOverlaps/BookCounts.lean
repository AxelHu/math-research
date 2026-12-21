import CutOverlaps.BookPrice

/-! For a sum of m subset sums, record the occurrence
count of each entry in the original list. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary

variable {E I : Type*} [AddCommMonoid E] [Fintype I] {m : ℕ}

def Fits (v : I → E) (p : Law E) :=
  ∀ x, ∃ s : Finset I, p.value x = ∑ i ∈ s, v i

def counts (r : Fin m → Finset I) (i : I) : Fin (m+1) :=
  ⟨(univ.filter fun j => i ∈ r j).card,Nat.lt_succ_of_le
    (card_filter_le _ _ |>.trans_eq (by simp))⟩

def read (v : I → E) (u : I → Fin (m+1)) :=
  ∑ i, (u i).val • v i

theorem reconstruct (v : I → E) (r : Fin m → Finset I) :
    (∑ j, ∑ i ∈ r j, v i) = read v (counts r) := by
  have one (j) : (∑ i ∈ r j, v i) = ∑ i, if i ∈ r j then v i else 0 := by
    rw [←sum_filter]
    simp
  simp_rw [one]
  rw [sum_comm,read]
  refine sum_congr rfl ?_
  intro i _
  rw [←sum_filter,sum_const]
  rfl

theorem bound (v : I → E) {p : Law E} (fit : Fits v p) :
    p.information ≤ Fintype.card I := by
  have one (x) : ∃ u : I → Fin (1+1), p.value x = read v u := by
    obtain ⟨s,h⟩ := fit x
    refine ⟨counts (fun _ : Fin 1 => s),?_⟩
    rw [←reconstruct,sum_const,card_univ,Fintype.card_fin,one_smul]
    exact h
  have le := choices p.mass (read (m := 1) v) one
  rw [Nat.cast_one,one_add_one_eq_two,div_self log_two_pos.ne',mul_one] at le
  exact le

theorem independent (v : I → E) {d : Fin m → Law E} (fit : ∀ j, Fits v (d j)) :
    sumEntropy d ≤ (Fintype.card I:ℝ) * (Real.log (m+1)/Real.log 2) := by
  apply choices _ (read v)
  intro x
  choose r eq using fun j => fit j (x j)
  refine ⟨counts r,?_⟩
  rw [←reconstruct,aggregate]
  exact sum_congr rfl fun j _ => eq j

end CutOverlaps.Dictionary

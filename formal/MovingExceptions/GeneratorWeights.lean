import MovingExceptions.DegreeConvex

/-! Count every coefficient in the expansion as a polynomial in
the generator. The two endpoint counts admit closed forms. -/
namespace MovingExceptions.Generator
open Finset

def width (b D e : ℕ) : ℕ := ∑ j ∈ range (D+1), M b ((D:ℤ) - e*j)

theorem shifted (D e j : ℕ) :
    (D:ℤ) - ↑(e+2:ℕ)*j + j = (D:ℤ) - ↑(e+1:ℕ)*j ∧
    (D:ℤ) - ↑(e+2:ℕ)*j - j = (D:ℤ) - ↑(e+3:ℕ)*j := by
  push_cast
  constructor <;> ring

theorem width_convex (b D e : ℕ) :
    2 * width (b+2) D (e+2) ≤ width (b+2) D (e+1) + width (b+2) D (e+3) := by
  unfold width
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := spaced b ((D:ℤ) - ↑(e+2:ℕ)*j) j
  rwa [(shifted D e j).1,(shifted D e j).2] at h

theorem degree_sum (b D : ℕ) :
    (∑ j ∈ range (D+1), Nat.multichoose b j) = Nat.multichoose (b+1) D := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,Nat.multichoose_succ_succ,add_comm]

theorem width_linear (b D : ℕ) : width b D 1 = Nat.multichoose (b+1) D := by
  unfold width
  rw [← degree_sum,← Finset.sum_range_reflect (f := fun j => Nat.multichoose b j)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [show (D:ℤ) - ↑(1:ℕ)*j = ↑(D+1-1-j:ℕ) by omega,M_nat]

theorem width_top (b D : ℕ) (hD : 0 < D) :
    width b D D = Nat.multichoose b D + 1 := by
  cases D with
  | zero => omega
  | succ n =>
    unfold width
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    have ht (j : ℕ) (_ : j ∈ range n) :
        M b ((↑(n+1:ℕ):ℤ) - ↑(n+1:ℕ)*↑(j+1+1:ℕ)) = 0 := by
      unfold M
      rw [if_pos]
      push_cast
      nlinarith
    rw [Finset.sum_eq_zero ht]
    simp [add_comm,M]
    omega

theorem width_none (D e : ℕ) (he : 0 < e) : width 0 D e ≤ 1 := by
  let s := range (D+1)
  have ha (j : ℕ) (h : D ≠ e*j) : M 0 ((D:ℤ) - e*j) = 0 := by
    unfold M
    split
    · rfl
    have h' : 0 < ((D:ℤ) - e*j).toNat := by
      have hh : (D:ℤ) ≠ ↑e*j := by exact_mod_cast h
      omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero h'.ne'
    rw [ha,Nat.multichoose_zero_succ]
  by_cases h : ∃ j ∈ s, D = e*j
  · obtain ⟨j,hj,hd⟩ := h
    unfold width
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [show (D:ℤ) - e*j = 0 by rw [hd,Nat.cast_mul,sub_self]]
      simp [M]
    · intro i _ hi
      exact ha i fun heq => hi (Nat.eq_of_mul_eq_mul_left he (heq.symm.trans hd))
  · push Not at h
    unfold width
    rw [Finset.sum_eq_zero (fun i hi => ha i (h i hi))]
    exact Nat.zero_le _

theorem width_one {D e : ℕ} (he : 0 < e) (hd : e ≤ D) : width 1 D e ≤ D+2-e := by
  let f := fun j : ℕ => M 1 ((D:ℤ) - e*j)
  have ht (j : ℕ) (_ : j ∈ range (D+1)) (hj : j ∉ range (D+2-e)) : f j = 0 := by
    rw [mem_range] at hj
    have h : (D:ℤ) - e*j < 0 := by
      have hm : (1:ℤ) ≤ ↑j := by omega
      have h' : (1:ℤ) ≤ ↑e := by omega
      have hv : (D:ℤ)+2 ≤ ↑e+↑j := by omega
      nlinarith
    simp only [f,M,if_pos h]
  have hle : range (D+2-e) ⊆ range (D+1) := Finset.range_mono (by omega)
  change (∑ j ∈ range (D+1), f j) ≤ _
  rw [← Finset.sum_subset hle ht]
  exact (Finset.sum_le_sum (g := fun _ => 1) (fun _ _ => by simp [f,M]; split <;> simp)).trans (by simp)

end MovingExceptions.Generator

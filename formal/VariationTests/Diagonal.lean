import VariationTests.Strip

/-! Rearrange the square of locations and delays by the time at which a
digit is removed. At a fixed time every term has the same future digits. -/

noncomputable section
namespace VariationTests
open Finset

variable {J : ℕ} {D E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def onTime (J t k : ℕ) : Prop := k ≤ t ∧ t-k < J

instance (J t k : ℕ) : Decidable (onTime J t k) := by
  unfold onTime
  infer_instance

omit [InnerProductSpace ℝ E] in
theorem sum_times (J : ℕ) (f : ℕ → ℕ → E) :
    (∑ t ∈ range (2*J), ∑ k ∈ range J, if onTime J t k then f (t-k) k else 0) =
      ∑ j ∈ range J, ∑ k ∈ range J, f j k := by
  rw [sum_comm, sum_comm (s := range J) (t := range J)]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [← sum_filter]
  refine sum_bij' (fun t _ => t-k) (fun j _ => j+k) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_range.mpr (mem_filter.mp ht).2.2
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter, mem_range, onTime]
    omega
  · intro t ht
    exact Nat.sub_add_cancel (mem_filter.mp ht).2.1
  · intro j _
    exact Nat.add_sub_cancel j k
  · intro t _
    rfl

variable [Fintype D] [Nonempty D]

def diagonal (J : ℕ) (v : ℕ → ℕ → (Fin (2*J) → D) → D → E)
    (t : ℕ) (s : Fin (2*J) → D) (a : D) :=
  ∑ k ∈ range J, if onTime J t k then centered (v (t-k) k s) a else 0

theorem diagonal_centered (v : ℕ → ℕ → (Fin (2*J) → D) → D → E)
    (t : ℕ) (s : Fin (2*J) → D) :
    (∑ a, diagonal J v t s a) = 0 := by
  unfold diagonal
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [sum_ite_irrel, centered_sum, sum_const_zero, ite_self]

/-- The identities use the values along sampled words, not hypotheses
on their distribution. The averaging identity includes the last delay. -/
structure Reduction (J : ℕ) (d : ℕ → Ω → D) (pad : D)
    (v : ℕ → ℕ → (Fin (2*J) → D) → D → E) (X : ℕ → ℕ → Ω → E) : Prop where
  read : ∀ j < J, ∀ k < J, ∀ x,
    v j k (suffix (2*J) pad d (j+k+1) x) (d (j+k) x) = X j k x
  shift : ∀ j < J, ∀ k < J, ∀ x,
    blend (uniform D) (v j k (suffix (2*J) pad d (j+k+1) x)) = X j (k+1) x

omit [Nonempty D] in
theorem Reduction.telescope {v : ℕ → ℕ → (Fin (2*J) → D) → D → E}
    {d : ℕ → Ω → D} {pad : D} {X : ℕ → ℕ → Ω → E}
    (h : Reduction J d pad v X) (x : Ω) :
    (∑ t ∈ range (2*J), diagonal J v t (suffix (2*J) pad d (t+1) x) (d t x)) =
      ∑ j ∈ range J, (X j 0 x - X j J x) := by
  let f (j k : ℕ) := X j k x - X j (k+1) x
  calc
    _ = ∑ t ∈ range (2*J), ∑ k ∈ range J,
        if onTime J t k then f (t-k) k else 0 := by
      refine sum_congr rfl fun t _ => sum_congr rfl fun k hk => ?_
      by_cases ht : onTime J t k
      · have hi := h.read (t-k) ht.2 k (mem_range.mp hk) x
        have he := h.shift (t-k) ht.2 k (mem_range.mp hk) x
        rw [Nat.sub_add_cancel ht.1] at hi he
        rw [if_pos ht, if_pos ht, centered, hi, he]
      · rw [if_neg ht, if_neg ht]
    _ = ∑ j ∈ range J, ∑ k ∈ range J, f j k := sum_times J f
    _ = _ := sum_congr rfl fun j _ => sum_range_sub' (fun k => X j k x) J

end VariationTests

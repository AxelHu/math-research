import LatticeStationarity.Complex

/-! A list stores digits from low to high powers. The normalized
prefix uses the reversed list and the inverse base. -/

noncomputable section

namespace LatticeStationarity

open Finset

variable {K : Type*} [Field K] {β : K} {S : Finset K}

def value (β : K) : List K → K
  | [] => 0
  | x :: t => x + β * value β t

theorem append_value (β : K) (a b : List K) :
    value β (a ++ b) = value β a + β ^ a.length * value β b := by
  induction a with
  | nil => simp [value]
  | cons x a ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

theorem reverse_value (hb : β ≠ 0) (a : List K) :
    β * value β a = β ^ a.length * value β⁻¹ a.reverse := by
  induction a with
  | nil => simp [value]
  | cons x a ih =>
    simp only [List.reverse_cons, List.length_cons, append_value, List.length_reverse,
      value, mul_zero, add_zero, pow_succ, inv_pow]
    have he : β ^ a.length * (β ^ a.length)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ hb)
    calc
      _ = β*x + β*(β*value β a) := by ring
      _ = β*x*(β ^ a.length * (β ^ a.length)⁻¹) +
          β * (β ^ a.length * value β⁻¹ a.reverse) := by rw [he, mul_one, ih]
      _ = _ := by ring

def Allowed (S : Finset K) (a : List K) : Prop := ∀ x ∈ a, x ∈ S

omit [Field K] in
theorem Allowed.reverse {a : List K} (h : Allowed S a) : Allowed S a.reverse :=
  fun x hx => h x (List.mem_reverse.mp hx)

theorem Allowed.digit_expansion {a : List K} (h : Allowed S a) (β : K) :
    ∃ f : ℕ → K, Uses S f a.length ∧ value β a = expansion β f a.length := by
  induction a with
  | nil =>
    refine ⟨fun _ => 0, ?_, by simp [value, expansion]⟩
    intro i hi
    simp at hi
  | cons x a ih =>
    obtain ⟨f,hf,he⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    let y : ℕ → K := fun i => if i = 0 then x else f (i-1)
    refine ⟨y,?_,?_⟩
    · rintro (_|i) hi
      · exact h x (by simp)
      · simpa [y] using hf i (Nat.lt_of_succ_lt_succ hi)
    rw [value, he, List.length_cons]
    simp only [expansion, sum_range_succ', y, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, pow_succ, pow_zero, mul_one, add_comm x, mul_sum]
    apply congrArg (· + x)
    exact sum_congr rfl fun i _ => by ring

theorem zero_value (β : K) (g : ℕ) :
    value β (List.replicate g 0) = 0 := by
  induction g with
  | zero => simp [value]
  | succ g ih => simp [List.replicate_succ, value, ih]

end LatticeStationarity

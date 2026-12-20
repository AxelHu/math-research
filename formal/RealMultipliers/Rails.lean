import RealMultipliers.Mobius

/-! Geometric sums on the two rails, read in composition order. -/
noncomputable section
namespace RealMultipliers.Example
open Letter Keys Masks Finset
variable {r b c : ℝ} {S : Finset ℕ} {ℓ : ℕ}

def signal (t : S → Bool) (i : ℕ) : Bool :=
  if h : i ∈ S then t ⟨i,h⟩ else false

def keyed (s : Bool) (t : S → Bool) : S → Bool := fun i => if s then !(t i) else t i

def railCode (ℓ : ℕ) (M : Letter) (t : ℕ → Bool) : List Letter :=
  rail ℓ (fun i => if t i then M else R)

def leftSum (r b : ℝ) (ℓ : ℕ) (t : ℕ → Bool) : ℝ :=
  b + ∑ i ∈ range ℓ, if t i then b * r^(ℓ-i) else 0

def rightSum (r c : ℝ) (ℓ : ℕ) (t : ℕ → Bool) : ℝ :=
  ∑ i ∈ range ℓ, if t i then c * r^i else 0

theorem left_sum_pos (hr : 0 < r) (hb : 0 < b) (ℓ : ℕ) (t : ℕ → Bool) :
    0 < leftSum r b ℓ t := by
  apply add_pos_of_pos_of_nonneg hb
  apply sum_nonneg
  intro i _
  split <;> positivity

theorem weighted_signal (hS : ∀ i : S, i.val < ℓ) (t : S → Bool) (w : ℕ → ℝ) :
    (∑ i ∈ range ℓ, if signal t i then w i else 0) = mass (fun i => w i.val) t := by
  have hin : S ⊆ range ℓ := fun i hi => mem_range.mpr (hS ⟨i,hi⟩)
  rw [← sum_subset hin (by intro i _ hi; simp [signal, hi]), ← sum_coe_sort]
  apply sum_congr rfl
  intro i _
  simp [signal, i.property]

theorem left_code (x : Key S) (ℓ : ℕ) :
    rail ℓ (left R F x) = railCode ℓ F (signal x.2) := by
  have h : left R F x = fun i => if signal x.2 i then F else R := by
    funext i
    by_cases hi : i ∈ S <;> simp [left, signal, hi]
  rw [h]; rfl

theorem right_code (x : Key S) (ℓ : ℕ) :
    rail ℓ (right R G x) = railCode ℓ G (signal (keyed x.1 x.2)) := by
  have h : right R G x = fun i => if signal (keyed x.1 x.2) i then G else R := by
    funext i
    by_cases hi : i ∈ S
    · simp only [right, signal, dif_pos hi, keyed]
      cases x.1 <;> cases x.2 ⟨i,hi⟩ <;> rfl
    · simp [right, signal, hi]
  rw [h]; rfl

theorem rail_cons (M : Letter) (t : ℕ → Bool) (ℓ : ℕ) :
    railCode (ℓ+1) M t =
      (if t 0 then M else R) :: railCode ℓ M (fun i => t (i+1)) := by
  unfold railCode rail
  rw [List.ofFn_succ]
  rfl

theorem left_succ (r b : ℝ) (ℓ : ℕ) (t : ℕ → Bool) :
    leftSum r b (ℓ+1) t =
      leftSum r b ℓ (fun i => t (i+1)) + if t 0 then b*r^(ℓ+1) else 0 := by
  unfold leftSum
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  ring

theorem right_succ (r c : ℝ) (ℓ : ℕ) (t : ℕ → Bool) :
    rightSum r c (ℓ+1) t =
      r * rightSum r c ℓ (fun i => t (i+1)) + if t 0 then c else 0 := by
  unfold rightSum
  rw [sum_range_succ', mul_sum, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  split <;> ring

end RealMultipliers.Example

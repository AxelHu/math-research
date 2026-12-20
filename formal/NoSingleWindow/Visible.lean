import NoSingleWindow.Chain

/-! The displacement code has exactly the fibres of the delayed digit sum. -/
namespace NoSingleWindow.Chain
open Finset

variable {d n : ℕ}

/-- The zeroth row encodes the incoming state. The others encode reflected digits. -/
def row (x : Chain d n) : ℕ → ℕ
  | 0 => 2 * x.1.val
  | k + 1 => if h : k < n then (x.2 ⟨k, h⟩).val else 0

theorem row_le (x : Chain d n) (k : ℕ) : row x k ≤ 2*d := by
  cases k with
  | zero => simp only [row]; omega
  | succ k =>
    rw [row]
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _

/-- Before reflection, the integer 2p+a codes the pair (a,p). -/
def raw (x : Chain d n) (k : ℕ) : ℕ :=
  if k % 2 = 0 then row x k else 2*d - row x k

theorem raw_le (x : Chain d n) (k : ℕ) : raw x k ≤ 2*d := by
  unfold raw
  split
  · exact row_le x k
  · exact Nat.sub_le _ _

theorem raw_legal (x : Chain d n) (k : ℕ) :
    raw x k % 2 ≤ 1 ∧ raw x k % 2 + raw x k / 2 ≤ d := by
  have := raw_le x k
  omega

theorem realize_rows (p a : ℕ → ℕ) (hzero : a 0 = 0)
    (ok : ∀ k ≤ n, a k ≤ 1 ∧ a k + p k ≤ d) :
    ∃ x : Chain d n, ∀ k ≤ n, raw x k = 2 * p k + a k := by
  have init := ok 0 (Nat.zero_le n)
  let f (i : Fin n) : Fin (2*d+1) :=
    let t := 2 * p (i.val+1) + a (i.val+1)
    ⟨if (i.val+1) % 2 = 0 then t else 2*d-t, by
      have := ok (i.val+1) i.isLt
      dsimp only [t]
      split <;> omega⟩
  refine ⟨(⟨p 0, by omega⟩, f), ?_⟩
  intro k hk
  cases k with
  | zero => simp [raw, row, hzero]
  | succ i =>
    have hi : i < n := hk
    have := ok (i+1) hk
    simp only [raw, row, dif_pos hi, f]
    split <;> omega

def output (x : Chain d n) (i : Fin n) : ℕ × ℕ :=
  (raw x (i.val+1) % 2, raw x (i.val+1) / 2 + raw x i.val / 2)

/-- A common displacement from row zero in reflected coordinates. -/
def Aligned (x y : Chain d n) (k : ℕ) : Prop :=
  (row x k : ℤ) - row y k = 2 * x.1.val - 2 * (y.1.val : ℤ)

theorem aligned_zero (x y : Chain d n) : Aligned x y 0 := by
  simp [Aligned, row]

theorem aligned_step {x y : Chain d n} (i : Fin n) (h : Aligned x y i.val) :
    Aligned x y (i.val+1) ↔ output x i = output y i := by
  have h₀ := row_le x i.val
  have h₁ := row_le y i.val
  have h₂ := row_le x (i.val+1)
  have h₃ := row_le y (i.val+1)
  unfold Aligned at h ⊢
  by_cases even : i.val % 2 = 0
  · have odd : (i.val+1)%2 ≠ 0 := by omega
    simp only [output, raw, if_pos even, if_neg odd, Prod.mk.injEq]
    omega
  · have next : (i.val+1)%2 = 0 := by omega
    simp only [output, raw, if_pos next, if_neg even, Prod.mk.injEq]
    omega

theorem output_eq_iff (x y : Chain d n) : output x = output y ↔ view x = view y := by
  have atRow (i : Fin n) : Aligned x y (i.val+1) ↔ view x i = view y i := by
    simp only [Aligned, row, dif_pos i.isLt, view, Fin.eta]
    omega
  constructor
  · intro h
    have all (k : ℕ) (hk : k ≤ n) : Aligned x y k := by
      induction k with
      | zero => exact aligned_zero x y
      | succ k ih =>
        exact (aligned_step ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk))).mpr (congrFun h _)
    funext i
    exact (atRow i).mp (all (i.val+1) i.isLt)
  · intro h
    have all (k : ℕ) (hk : k ≤ n) : Aligned x y k := by
      cases k with
      | zero => exact aligned_zero x y
      | succ k => exact (atRow ⟨k, hk⟩).mpr (congrFun h _)
    funext i
    exact (aligned_step i (all i.val i.isLt.le)).mp (all (i.val+1) i.isLt)

theorem card_output (d n : ℕ) :
    ((univ : Finset (Chain d n)).image output).card =
      (d+1) * (2*d+1)^n - d * (2*d-1)^n := by
  rw [← card_view]
  have eq : (univ : Finset (Chain d n)).image output = (canonical d n).image output := by
    refine Subset.antisymm ?_ (image_subset_image (subset_univ _))
    rw [image_subset_iff]
    intro x _
    have mem : view x ∈ (canonical d n).image view := by
      rw [← view_image]
      exact mem_image_of_mem _ (mem_univ x)
    obtain ⟨y, hy, he⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨y, hy, (output_eq_iff y x).mpr he⟩
  rw [eq, view_image, card_image_iff.mpr view_injective_on]
  refine card_image_iff.mpr ?_
  intro x hx y hy h
  exact view_injective_on hx hy ((output_eq_iff x y).mp h)

end NoSingleWindow.Chain

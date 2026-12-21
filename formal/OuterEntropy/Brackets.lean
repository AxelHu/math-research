import Mathlib.Data.Int.ModEq
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer brackets for moving cubes. The scales are chosen before the corners. -/
namespace OuterEntropy.Brackets

/-- Uniform size, parity, room for rounding, and additive error bounds. -/
structure Lengths (M n s a b : ℤ) : Prop where
  inner_pos : 0 < a
  outer_pos : 0 < b
  inner_odd : Odd a
  outer_odd : Odd b
  inner_ge : M - 3 ≤ a
  ordered : a ≤ b
  outer_le : b ≤ 2*M + 3
  inner_room : a*s + s ≤ n
  outer_room : n + s ≤ b*s
  inner_error : n - 3*s ≤ a*s
  outer_error : b*s ≤ n + 3*s

/-- A dyadic scale covering every integer side length at least M. -/
theorem dyadicScale {M n : ℤ} (hM : 4 ≤ M) (hn : M ≤ n) :
    ∃ k : ℕ, M * (2:ℤ)^k ≤ n ∧ n < 2*M * (2:ℤ)^k := by
  have aux (j : ℕ) : ∃ k : ℕ,
      M * (2:ℤ)^k ≤ M + (j:ℤ) ∧ M + (j:ℤ) < 2*M * (2:ℤ)^k := by
    induction j with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
      omega
    | succ j ih =>
      obtain ⟨k, hl, hr⟩ := ih
      rw [Nat.cast_succ]
      by_cases h : M + (j:ℤ) + 1 < 2*M*(2:ℤ)^k
      · exact ⟨k, by omega, by omega⟩
      · have heq : M + (j:ℤ) + 1 = 2*M*(2:ℤ)^k := by omega
        refine ⟨k+1, ?_⟩
        rw [pow_succ]
        constructor <;> nlinarith
  obtain ⟨k, hl, hr⟩ := aux (n - M).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ n - M)] at hl hr
  exact ⟨k, by omega, by omega⟩

/-- A single pair works for any positive integer scale satisfying the two scale bounds.
Take the adjacent even multiple 2*t*s below n and use the odd indices 2*t-1, 2*t+3. -/
theorem uniformLengths {M n s : ℤ} (hM : 4 ≤ M) (hs : 0 < s)
    (hlo : M*s ≤ n) (hhi : n < 2*M*s) :
    ∃ a b : ℤ, Lengths M n s a b := by
  let t := n / (2*s)
  have hden : 0 < 2*s := by omega
  have hr₀ := Int.emod_nonneg n (ne_of_gt hden)
  have hr₁ := Int.emod_lt_of_pos n hden
  have he := Int.emod_add_mul_ediv n (2*s)
  change n % (2*s) + 2*s*t = n at he
  have hfloor : (2*t)*s ≤ n := by nlinarith
  have hnext : n < (2*t+2)*s := by nlinarith
  have hm : M < 2*t+2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hs.le
    omega
  have ht : 2*t < 2*M := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hs.le
    omega
  refine ⟨2*t-1, 2*t+3, ?_⟩
  constructor
  · omega
  · omega
  · exact ⟨t-1, by ring⟩
  · exact ⟨t+1, by ring⟩
  · omega
  · omega
  · omega
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Coordinate rounding works on the entire integer line, including negative offsets. -/
theorem roundCorners (x z : ℤ) {s : ℤ} (hs : 0 < s) :
    ∃ u v : ℤ, u ≡ z [ZMOD s] ∧ v ≡ z [ZMOD s] ∧
      v ≤ x ∧ x < v+s ∧ x ≤ u ∧ u < x+s := by
  let q := (x-z) / s
  let v := z + s*q
  have hr₀ := Int.emod_nonneg (x-z) (ne_of_gt hs)
  have hr₁ := Int.emod_lt_of_pos (x-z) hs
  have he := Int.emod_add_mul_ediv (x-z) s
  change (x-z) % s + s*q = x-z at he
  have hv : v ≤ x ∧ x < v+s := by dsimp [v]; omega
  have hmod (j : ℤ) : z+s*j ≡ z [ZMOD s] := by
    simp [Int.ModEq, Int.add_emod]
  by_cases hx : x = v
  · exact ⟨v, v, hmod q, hmod q, hv.1, hv.2, by omega, by omega⟩
  · have hmod' : v+s ≡ z [ZMOD s] := by
      rw [show v+s = z+s*(q+1) by dsimp [v]; ring]
      exact hmod (q+1)
    exact ⟨v+s, v, hmod', hmod q, hv.1, hv.2, by omega, by omega⟩

/-- Endpoint inequalities, and explicitly both half-open interval containments. -/
theorem intervalAt {M n s a b : ℤ} (hs : 0 < s) (h : Lengths M n s a b) (x z : ℤ) :
    ∃ u v : ℤ, u ≡ z [ZMOD s] ∧ v ≡ z [ZMOD s] ∧ v ≤ x ∧ x ≤ u ∧
      u+a*s ≤ x+n ∧ x+n ≤ v+b*s ∧
      Set.Ico u (u+a*s) ⊆ Set.Ico x (x+n) ∧
      Set.Ico x (x+n) ⊆ Set.Ico v (v+b*s) := by
  obtain ⟨u, v, hu, hv, hvx, hxv, hxu, hux⟩ := roundCorners x z hs
  have hi := h.inner_room
  have ho := h.outer_room
  have hi' : u+a*s ≤ x+n := by omega
  have ho' : x+n ≤ v+b*s := by omega
  exact ⟨u, v, hu, hv, hvx, hxu, hi', ho',
    fun _ hy => ⟨hxu.trans hy.1, hy.2.trans_le hi'⟩,
    fun _ hy => ⟨hvx.trans hy.1, hy.2.trans_le ho'⟩⟩

/-- The same two odd lengths work simultaneously for every coordinate, x and z. -/
theorem movingBrackets {M n : ℤ} (hM : 4 ≤ M) (hn : M ≤ n) :
    ∃ k : ℕ, let s := (2:ℤ)^k
      M*s ≤ n ∧ n < 2*M*s ∧ ∃ a b : ℤ, Lengths M n s a b ∧
        ∀ x z : ℤ, ∃ u v : ℤ, u ≡ z [ZMOD s] ∧ v ≡ z [ZMOD s] ∧ v ≤ x ∧ x ≤ u ∧
          u+a*s ≤ x+n ∧ x+n ≤ v+b*s ∧
          Set.Ico u (u+a*s) ⊆ Set.Ico x (x+n) ∧
          Set.Ico x (x+n) ⊆ Set.Ico v (v+b*s) := by
  obtain ⟨k, hl, hr⟩ := dyadicScale hM hn
  have hs : 0 < (2:ℤ)^k := pow_pos (by decide) _
  obtain ⟨a, b, h⟩ := uniformLengths hM hs hl hr
  exact ⟨k, hl, hr, a, b, h, intervalAt hs h⟩

/-- A coordinate product of half-open integer intervals. -/
def cube {ι : Type*} (x : ι → ℤ) (n : ℤ) : Set (ι → ℤ) :=
  {y | ∀ i, y i ∈ Set.Ico (x i) (x i+n)}

/-- In particular this applies to `ι = Fin d`; the offsets may differ by coordinate. -/
theorem cubeAt {ι : Type*} {M n s a b : ℤ} (hs : 0 < s) (h : Lengths M n s a b)
    (x z : ι → ℤ) :
    ∃ u v : ι → ℤ,
      (∀ i, u i ≡ z i [ZMOD s] ∧ v i ≡ z i [ZMOD s] ∧ v i ≤ x i ∧ x i ≤ u i) ∧
      cube u (a*s) ⊆ cube x n ∧ cube x n ⊆ cube v (b*s) := by
  classical
  choose u v hcoord using fun i => intervalAt hs h (x i) (z i)
  exact ⟨u, v, fun i => ⟨(hcoord i).1, (hcoord i).2.1, (hcoord i).2.2.1,
    (hcoord i).2.2.2.1⟩,
    fun _ hy i => (hcoord i).2.2.2.2.2.2.1 (hy i),
    fun _ hy i => (hcoord i).2.2.2.2.2.2.2 (hy i)⟩

end OuterEntropy.Brackets

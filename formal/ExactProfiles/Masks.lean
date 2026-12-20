import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite arithmetic of the low-block masks. No irrationality assumption is used. -/
namespace ExactProfiles.Masks

noncomputable section
open Finset

/-- Cumulative floor at time `k`. -/
def level (r t : ℝ) (k : ℕ) : ℤ := ⌊(k : ℝ) * r + t⌋

/-- The actual consecutive-floor difference, with positions numbered from zero. -/
def bit (r t : ℝ) (i : ℕ) : ℤ := level r t (i+1) - level r t i

private theorem small_increment (x d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    ⌊x⌋ ≤ ⌊x + d⌋ ∧ ⌊x + d⌋ ≤ ⌊x⌋ + 1 := by
  constructor
  · exact Int.floor_mono (by linarith)
  · rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)

/-- All letters are binary, for every real phase. -/
theorem bit_zero_or_one (r t : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (i : ℕ) :
    bit r t i = 0 ∨ bit r t i = 1 := by
  have ⟨h₀, h₁⟩ := small_increment ((i : ℝ)*r+t) r hr₀.le hr₁.le
  have e : ((i+1 : ℕ) : ℝ)*r+t = (i : ℝ)*r+t+r := by push_cast; ring
  simp only [bit, level, e]
  omega

/-- Exact telescoping identity for the actual word, including an empty window. -/
theorem sum_bits (r t : ℝ) (b n : ℕ) :
    ∑ i ∈ range n, bit r t (b+i) = level r t (b+n) - level r t b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [bit, Nat.add_assoc]
    omega

/-- The error bound is in fact strict, with no hypothesis on phase or slope. -/
theorem window_error_lt_one (r t : ℝ) (b n : ℕ) :
    |((∑ i ∈ range n, bit r t (b+i) : ℤ) : ℝ) - (n : ℝ)*r| < 1 := by
  rw [sum_bits]
  simp only [level, Nat.cast_add, Int.cast_sub]
  have a := Int.floor_le ((b : ℝ)*r+t)
  have a' := Int.lt_floor_add_one ((b : ℝ)*r+t)
  have z := Int.floor_le (((b : ℝ)+n)*r+t)
  have z' := Int.lt_floor_add_one (((b : ℝ)+n)*r+t)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Shifting the start translates the phase, reduced modulo one. -/
theorem shift_bit (r t : ℝ) (b i : ℕ) :
    bit r t (b+i) = bit r (Int.fract ((b : ℝ)*r+t)) i := by
  have shift (k : ℕ) :
      level r (Int.fract ((b : ℝ)*r+t)) k =
        level r t (b+k) - ⌊(b : ℝ)*r+t⌋ := by
    unfold level Int.fract
    rw [show (k : ℝ)*r + ((b : ℝ)*r+t-↑⌊(b : ℝ)*r+t⌋) =
      ((b+k : ℕ) : ℝ)*r+t-↑⌊(b : ℝ)*r+t⌋ by push_cast; ring,
      Int.floor_sub_intCast]
  simp only [bit, shift, Nat.add_assoc]
  omega

/-- Length-`n` prefix as an honest finite word of actual increments. -/
def word (r t : ℝ) (n : ℕ) : Fin n → ℤ := fun i => bit r t i.val

private theorem level_zero {r t : ℝ} (ht : t ∈ Set.Ico 0 1) : level r t 0 = 0 := by
  simpa [level] using (Int.floor_eq_zero_iff.mpr ht)

/-- On the fundamental interval equal prefixes are equivalent to equal partial floors. -/
theorem word_eq_iff_levels {r t u : ℝ} (ht : t ∈ Set.Ico 0 1)
    (hu : u ∈ Set.Ico 0 1) (n : ℕ) :
    word r t n = word r u n ↔ ∀ k ≤ n, level r t k = level r u k := by
  constructor
  · intro h k
    induction k with
    | zero => intro _; rw [level_zero ht, level_zero hu]
    | succ k ih =>
      intro hk
      have h₀ := ih (by omega)
      have hd := congrFun h (⟨k, by omega⟩ : Fin n)
      change level r t (k+1) - level r t k = level r u (k+1) - level r u k at hd
      omega
  · intro h
    funext i
    exact congrArg₂ (· - ·) (h (i.val+1) (by omega)) (h i.val i.isLt.le)

/-- Coordinates whose partial floors have risen from their values at phase zero. -/
private def jumps (r t : ℝ) (n : ℕ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i : Fin n => level r 0 (i.val+1) < level r t (i.val+1)

private theorem jumps_mono (r : ℝ) (n : ℕ) {t u : ℝ} (h : t ≤ u) :
    jumps r t n ⊆ jumps r u n := by
  classical
  intro i hi
  simp only [jumps, mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi (Int.floor_mono (add_le_add_right h _))

private theorem word_eq_of_rank_eq {r t u : ℝ} (ht : t ∈ Set.Ico 0 1)
    (hu : u ∈ Set.Ico 0 1) (n : ℕ) (hc : (jumps r t n).card = (jumps r u n).card) :
    word r t n = word r u n := by
  classical
  have hj : jumps r t n = jumps r u n := by
    rcases le_total t u with h | h
    · exact eq_of_subset_of_card_le (jumps_mono r n h) hc.ge
    · exact (eq_of_subset_of_card_le (jumps_mono r n h) hc.le).symm
  apply (word_eq_iff_levels ht hu n).mpr
  intro k hk
  cases k with
  | zero => rw [level_zero ht, level_zero hu]
  | succ k =>
    let i : Fin n := ⟨k, by omega⟩
    have hm : i ∈ jumps r t n ↔ i ∈ jumps r u n := by rw [hj]
    simp only [jumps, mem_filter, mem_univ, true_and] at hm
    have bounds (v : ℝ) (hv : v ∈ Set.Ico 0 1) :
        level r 0 (k+1) ≤ level r v (k+1) ∧ level r v (k+1) ≤ level r 0 (k+1) + 1 := by
      simpa only [level, add_zero] using
        small_increment (((k+1 : ℕ) : ℝ)*r) v hv.1 hv.2.le
    have ⟨ht₀, ht₁⟩ := bounds t ht
    have ⟨hu₀, hu₁⟩ := bounds u hu
    change (level r 0 (k+1) < level r t (k+1) ↔ level r 0 (k+1) < level r u (k+1)) at hm
    omega

/-- The set of all phase prefixes is finite and has size at most `n+1`.
The proof counts ranks of nested subsets of the `n` partial floors. -/
theorem prefixes_card (r : ℝ) (n : ℕ) :
    ((fun t => word r t n) '' Set.Ico 0 1).Finite ∧ ((fun t => word r t n) '' Set.Ico 0 1).ncard ≤ n+1 := by
  classical
  let realizes (k : Fin (n+1)) (t : ℝ) :=
    t ∈ Set.Ico 0 1 ∧ (jumps r t n).card = k.val
  let rep (k : Fin (n+1)) : ℝ :=
    if h : ∃ t, realizes k t then Classical.choose h else 0
  let cover : Finset (Fin n → ℤ) := univ.image fun k : Fin (n+1) => word r (rep k) n
  have hs : (fun t => word r t n) '' Set.Ico 0 1 ⊆ (cover : Set (Fin n → ℤ)) := by
    rintro _ ⟨t, ht, rfl⟩
    let k : Fin (n+1) := ⟨(jumps r t n).card, by
      have hz := Finset.card_le_univ (jumps r t n)
      simpa using Nat.lt_succ_of_le hz⟩
    have he : ∃ v, realizes k v := ⟨t, ht, rfl⟩
    have hv : realizes k (rep k) := by simpa [rep, he] using Classical.choose_spec he
    exact mem_image.mpr ⟨k, mem_univ _, word_eq_of_rank_eq hv.1 ht n hv.2⟩
  refine ⟨cover.finite_toSet.subset hs, (Set.ncard_le_ncard hs cover.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- Literal floor API, without an abstract word hypothesis. -/
theorem floor_bit (r t : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (i : ℕ) :
    ⌊((i : ℝ)+1)*r+t⌋ - ⌊(i : ℝ)*r+t⌋ = 0 ∨
    ⌊((i : ℝ)+1)*r+t⌋ - ⌊(i : ℝ)*r+t⌋ = 1 := by
  simpa only [bit, level, Nat.cast_add_one] using bit_zero_or_one r t hr₀ hr₁ i

/-- Actual integer count of ones minus its predicted value, with strict error. -/
theorem floor_window (r t : ℝ) (b n : ℕ) :
    |((∑ i ∈ range n,
      (⌊(((b+i : ℕ) : ℝ)+1)*r+t⌋ - ⌊((b+i : ℕ) : ℝ)*r+t⌋) : ℤ) : ℝ) - (n : ℝ)*r| < 1 := by
  simpa only [bit, level, Nat.cast_add_one] using window_error_lt_one r t b n

/-- Restarting at the indicated valid phase reproduces every letter of the tail. -/
theorem floor_restart (r t : ℝ) (b : ℕ) :
    let u := Int.fract ((b : ℝ)*r+t)
    u ∈ Set.Ico 0 1 ∧ ∀ i : ℕ,
      ⌊(((b+i : ℕ) : ℝ)+1)*r+t⌋ - ⌊((b+i : ℕ) : ℝ)*r+t⌋ =
      ⌊((i : ℝ)+1)*r+u⌋ - ⌊(i : ℝ)*r+u⌋ := by
  refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun i => ?_⟩
  simpa only [bit, level, Nat.cast_add_one] using shift_bit r t b i

/-- Direct cardinality statement for the actual floor words indexed by all legal phases. -/
theorem floor_prefixes (r : ℝ) (n : ℕ) :
    let W := (fun (t : ℝ) (i : Fin n) =>
      ⌊((i.val : ℝ)+1)*r+t⌋ - ⌊(i.val : ℝ)*r+t⌋) '' Set.Ico 0 1
    W.Finite ∧ W.ncard ≤ n+1 := by
  have hw (t : ℝ) : word r t n = fun i : Fin n =>
      ⌊((i.val : ℝ)+1)*r+t⌋ - ⌊(i.val : ℝ)*r+t⌋ := by
    funext i
    simp only [word, bit, level, Nat.cast_add_one]
  simpa only [hw] using prefixes_card r n

end
end ExactProfiles.Masks
